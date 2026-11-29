// Short-sighted: a Rubik's Cube solver for shallow scrambles (16-18 moves).
//
// Design (written from scratch for this bounty):
//   * A cubie model (corner/edge permutation + orientation) in the standard
//     Kociemba numbering: corners URF UFL ULB UBR DFR DLF DBL DRB, edges
//     UR UF UL UB DR DF DL DB FR FL BL BR. The 18 moves are face x power.
//   * Coordinate move tables (twist, flip, slice combination, corner
//     permutation, slice-sorted, UD-edge permutation) built at startup by
//     decoding a representative of each coordinate, applying a move and
//     re-encoding.
//   * Exact BFS distance tables over small projections of the state, used as
//     admissible heuristics: (twist x slice), (flip x slice), corner
//     permutation, slice-sorted, and in the subgroup (corner perm x slice
//     perm) and (UD edge perm x slice perm).
//   * A two-phase search (phase 1 into the <U,D,R2,F2,L2,B2> subgroup, then
//     phase 2 inside it) enumerates phase-1 solutions by increasing depth and
//     keeps the shortest total it can prove within its node budget.
//   * An IDA* improver then attacks the incumbent length directly on the
//     full cube: either it finds a shorter solution, proves the incumbent
//     optimal, or spends its node cap and stops.
//   * Every budget is counted in search nodes, never in wall-clock time, so
//     two executions of this program on the same set write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';

// ---------------------------------------------------------------- cubies --
// The six clockwise quarter turns as cubie permutations/orientation changes
// (the move definitions of the cube: corner/edge numbering as above).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

// compose(A, B): the cubie transform of doing A's turns, then B's turns,
// in the convention state' [to] = state[A.cp[to]] for a move A.
function compose(A, B) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) {
    const from = B.cp[to];
    cp[to] = A.cp[from];
    co[to] = (A.co[from] + B.co[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    const from = B.ep[to];
    ep[to] = A.ep[from];
    eo[to] = (A.eo[from] + B.eo[to]) % 2;
  }
  return { cp, co, ep, eo };
}

const IDENTITY = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
// MOVES[m], m = face * 3 + power (0 quarter, 1 half, 2 counter-quarter).
const MOVES = [];
for (let f = 0; f < 6; f++) {
  const once = BASIC[f];
  const twice = compose(once, once);
  MOVES.push(once, twice, compose(twice, once));
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Face-pair pruning shared by every search below: never turn the same face
// twice running, and turn opposite faces only in the canonical order
// (U before D, R before L, F before B). Opposite turns commute, so some
// shortest solution always survives this pruning.
function faceAllowed(face, prevFace) {
  if (prevFace < 0) return true;
  if (face === prevFace) return false;
  if (face === prevFace - 3) return false; // prev was D/L/B: its pair may not follow
  return true;
}

// ------------------------------------------------------------ coordinates --
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) {
  BINOM.push([]);
  for (let k = 0; k <= 12; k++) {
    BINOM[n].push(k === 0 ? 1 : k > n ? 0 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]);
  }
}

function permEncode(p, n) {
  let rank = 0;
  for (let i = 0; i < n - 1; i++) {
    let cnt = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) cnt++;
    rank += cnt * FACT[n - 1 - i];
  }
  return rank;
}
function permDecode(rank, n) {
  const rest = [];
  for (let i = 0; i < n; i++) rest.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const idx = (rank / f) | 0;
    rank -= idx * f;
    p[i] = rest.splice(idx, 1)[0];
  }
  return p;
}

function twistEncode(co) {
  let idx = 0;
  for (let i = 0; i < 7; i++) idx = idx * 3 + co[i];
  return idx;
}
function twistDecode(idx) {
  const co = new Array(8);
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = idx % 3; idx = (idx / 3) | 0; sum += co[i]; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function flipEncode(eo) {
  let idx = 0;
  for (let i = 0; i < 11; i++) idx = idx * 2 + eo[i];
  return idx;
}
function flipDecode(idx) {
  const eo = new Array(12);
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = idx % 2; idx = (idx / 2) | 0; sum += eo[i]; }
  eo[11] = sum % 2;
  return eo;
}
// The slice combination: which four positions hold the slice edges (8..11),
// ranked in the combinatorial number system (colex order).
function sliceEncode(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return BINOM[pos[0]][1] + BINOM[pos[1]][2] + BINOM[pos[2]][3] + BINOM[pos[3]][4];
}
function slicePositions(rank) {
  const pos = new Array(4);
  for (let k = 4; k >= 1; k--) {
    let s = k - 1;
    while (BINOM[s + 1][k] <= rank) s++;
    pos[k - 1] = s;
    rank -= BINOM[s][k];
  }
  return pos;
}
// A representative edge permutation for a slice combination: slice edges in
// order in their positions, the other edges in order elsewhere.
function sliceRep(rank) {
  const pos = slicePositions(rank);
  const ep = new Array(12);
  let e = 0, s = 0;
  for (let i = 0; i < 12; i++) {
    if (s < 4 && pos[s] === i) { ep[i] = 8 + s; s++; } else { ep[i] = e; e++; }
  }
  return ep;
}
// Slice-sorted coordinate: combination * 24 + the permutation of the four
// slice edges in position order.
function sliceSortedEncode(ep) {
  const seq = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) seq.push(ep[i] - 8);
  return sliceEncode(ep) * 24 + permEncode(seq, 4);
}
function sliceSortedRep(coord) {
  const comb = (coord / 24) | 0;
  const perm = permDecode(coord % 24, 4);
  const pos = slicePositions(comb);
  const ep = new Array(12);
  let e = 0, s = 0;
  for (let i = 0; i < 12; i++) {
    if (s < 4 && pos[s] === i) { ep[i] = 8 + perm[s]; s++; } else { ep[i] = e; e++; }
  }
  return ep;
}

// ------------------------------------------------------------- move tables --
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_CPERM = 40320, N_SS = 11880, N_SPERM = 24;
const twistMove = new Int32Array(N_TWIST * 18);
const flipMove = new Int32Array(N_FLIP * 18);
const sliceMove = new Int32Array(N_SLICE * 18);
const cpermMove = new Int32Array(N_CPERM * 18);
const ssMove = new Int32Array(N_SS * 18);

function buildMoveTables() {
  for (let t = 0; t < N_TWIST; t++) {
    const co = twistDecode(t);
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      const nc = new Array(8);
      for (let to = 0; to < 8; to++) nc[to] = (co[mv.cp[to]] + mv.co[to]) % 3;
      twistMove[t * 18 + m] = twistEncode(nc);
    }
  }
  for (let t = 0; t < N_FLIP; t++) {
    const eo = flipDecode(t);
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      const ne = new Array(12);
      for (let to = 0; to < 12; to++) ne[to] = (eo[mv.ep[to]] + mv.eo[to]) % 2;
      flipMove[t * 18 + m] = flipEncode(ne);
    }
  }
  for (let t = 0; t < N_SLICE; t++) {
    const ep = sliceRep(t);
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      const ne = new Array(12);
      for (let to = 0; to < 12; to++) ne[to] = ep[mv.ep[to]];
      sliceMove[t * 18 + m] = sliceEncode(ne);
    }
  }
  for (let t = 0; t < N_CPERM; t++) {
    const cp = permDecode(t, 8);
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      const nc = new Array(8);
      for (let to = 0; to < 8; to++) nc[to] = cp[mv.cp[to]];
      cpermMove[t * 18 + m] = permEncode(nc, 8);
    }
  }
  for (let t = 0; t < N_SS; t++) {
    const ep = sliceSortedRep(t);
    for (let m = 0; m < 18; m++) {
      const mv = MOVES[m];
      const ne = new Array(12);
      for (let to = 0; to < 12; to++) ne[to] = ep[mv.ep[to]];
      ssMove[t * 18 + m] = sliceSortedEncode(ne);
    }
  }
}

// The ten phase-2 moves: U and D in every power, the side faces in halves.
const PH2 = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const cpermMove2 = new Int32Array(N_CPERM * 10);
const epermMove2 = new Int32Array(N_CPERM * 10);
const spermMove2 = new Int32Array(N_SPERM * 10);
let SLICE_GOAL = 0; // slice combination of the solved cube (edges 8..11 home)

function buildPhase2Tables() {
  SLICE_GOAL = sliceEncode(IDENTITY.ep);
  for (let t = 0; t < N_CPERM; t++) {
    for (let k = 0; k < 10; k++) cpermMove2[t * 10 + k] = cpermMove[t * 18 + PH2[k]];
  }
  // UD edge permutation: the Lehmer rank of ep[0..7] while the slice edges
  // sit in the slice in order (a representative of each phase-2 coordinate).
  for (let t = 0; t < N_CPERM; t++) {
    const perm = permDecode(t, 8);
    const ep = new Array(12);
    for (let i = 0; i < 8; i++) ep[i] = perm[i];
    for (let i = 8; i < 12; i++) ep[i] = i;
    for (let k = 0; k < 10; k++) {
      const mv = MOVES[PH2[k]];
      const ne = new Array(12);
      for (let to = 0; to < 12; to++) ne[to] = ep[mv.ep[to]];
      epermMove2[t * 10 + k] = permEncode(ne.slice(0, 8), 8);
    }
  }
  const goalSS = SLICE_GOAL * 24;
  for (let t = 0; t < N_SPERM; t++) {
    for (let k = 0; k < 10; k++) spermMove2[t * 10 + k] = ssMove[(goalSS + t) * 18 + PH2[k]] % 24;
  }
}

// ------------------------------------------------------- distance (BFS) tables --
// Exact BFS distances over a product of two coordinates driven by flat move
// tables: an admissible heuristic for any search whose moves project onto
// the same tables.
function bfsProduct(nA, moveA, nB, moveB, moves, startA, startB) {
  const dist = new Int8Array(nA * nB).fill(-1);
  let frontier = new Int32Array(nA * nB);
  let next = new Int32Array(nA * nB);
  let fCount = 0, nCount = 0;
  const start = startA * nB + startB;
  dist[start] = 0;
  frontier[fCount++] = start;
  let depth = 0;
  while (fCount > 0) {
    depth++;
    nCount = 0;
    for (let i = 0; i < fCount; i++) {
      const s = frontier[i];
      const a = (s / nB) | 0;
      const b = s - a * nB;
      const aRow = a * moves.length, bRow = b * moves.length;
      for (let k = 0; k < moves.length; k++) {
        const ns = moveA[aRow + k] * nB + moveB[bRow + k];
        if (dist[ns] < 0) { dist[ns] = depth; next[nCount++] = ns; }
      }
    }
    const tmp = frontier; frontier = next; next = tmp;
    fCount = nCount;
  }
  return dist;
}
function bfsSingle(n, move, moves, start) {
  const dist = new Int8Array(n).fill(-1);
  let frontier = new Int32Array(n);
  let next = new Int32Array(n);
  let fCount = 0, nCount = 0;
  dist[start] = 0;
  frontier[fCount++] = start;
  let depth = 0;
  while (fCount > 0) {
    depth++;
    nCount = 0;
    for (let i = 0; i < fCount; i++) {
      const s = frontier[i];
      const row = s * moves.length;
      for (let k = 0; k < moves.length; k++) {
        const ns = move[row + k];
        if (dist[ns] < 0) { dist[ns] = depth; next[nCount++] = ns; }
      }
    }
    const tmp = frontier; frontier = next; next = tmp;
    fCount = nCount;
  }
  return dist;
}

const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const TEN = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
let distTS, distFS, distCP, distSS, distP1, distP2;

function buildDistanceTables() {
  distTS = bfsProduct(N_TWIST, twistMove, N_SLICE, sliceMove, ALL18, 0, SLICE_GOAL);
  distFS = bfsProduct(N_FLIP, flipMove, N_SLICE, sliceMove, ALL18, 0, SLICE_GOAL);
  distCP = bfsSingle(N_CPERM, cpermMove, ALL18, 0);
  distSS = bfsSingle(N_SS, ssMove, ALL18, SLICE_GOAL * 24);
  distP1 = bfsProduct(N_CPERM, cpermMove2, N_SPERM, spermMove2, TEN, 0, 0);
  distP2 = bfsProduct(N_CPERM, epermMove2, N_SPERM, spermMove2, TEN, 0, 0);
}

// ------------------------------------------------------------- facelet input --
// The net (Kociemba's order U R F D L B, nine facelets a face), transcribed
// from the cube's definition: facelet indices of each corner and edge slot.
const cf = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [cf('U', 9), cf('R', 1), cf('F', 3)], [cf('U', 7), cf('F', 1), cf('L', 3)],
  [cf('U', 1), cf('L', 1), cf('B', 3)], [cf('U', 3), cf('B', 1), cf('R', 3)],
  [cf('D', 3), cf('F', 9), cf('R', 7)], [cf('D', 1), cf('L', 9), cf('F', 7)],
  [cf('D', 7), cf('B', 9), cf('L', 7)], [cf('D', 9), cf('R', 9), cf('B', 7)],
];
const EDGE_FACELET = [
  [cf('U', 6), cf('R', 2)], [cf('U', 8), cf('F', 2)], [cf('U', 4), cf('L', 2)], [cf('U', 2), cf('B', 2)],
  [cf('D', 6), cf('R', 8)], [cf('D', 2), cf('F', 8)], [cf('D', 4), cf('L', 8)], [cf('D', 8), cf('B', 8)],
  [cf('F', 6), cf('R', 4)], [cf('F', 4), cf('L', 6)], [cf('B', 6), cf('L', 4)], [cf('B', 4), cf('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) {
      if (CORNER_COLOR[k][0] === s[CORNER_FACELET[i][ori]] && CORNER_COLOR[k][1] === c1 && CORNER_COLOR[k][2] === c2) { j = k; break; }
    }
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = -1, o = 0;
    for (let k = 0; k < 12; k++) if (EDGE_COLOR[k][0] === a && EDGE_COLOR[k][1] === b) { j = k; break; }
    if (j < 0) {
      for (let k = 0; k < 12; k++) if (EDGE_COLOR[k][0] === b && EDGE_COLOR[k][1] === a) { j = k; break; }
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}

function applyMoves(cube, moves) {
  let cur = cube;
  for (const m of moves) cur = compose(cur, MOVES[m]);
  return cur;
}
// The inverse cube: solving it and inverting the move sequence (reverse
// order, quarter turns swapped with counter-quarters) solves the original
// in the same number of moves, through a different search tree.
function inverseCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}
function invertSequence(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) {
    const m = moves[i];
    out.push(((m / 3) | 0) * 3 + [2, 1, 0][m % 3]);
  }
  return out;
}
function isSolvedCube(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function coordsOf(c) {
  return {
    twist: twistEncode(c.co),
    flip: flipEncode(c.eo),
    slice: sliceEncode(c.ep),
    cperm: permEncode(c.cp, 8),
    ss: sliceSortedEncode(c.ep),
    sperm: sliceSortedEncode(c.ep) % 24,
    eperm: permEncode(c.ep.slice(0, 8), 8),
  };
}

// ----------------------------------------------------------------- searches --
// Phase 1: enumerate move sequences of exactly `depth` that land in the
// subgroup (twist 0, flip 0, slice home). Calls visit(path) on each; when
// visit returns true the enumeration stops early. Node-capped via budget.
function enumeratePhase1(root, depth, budget, visit) {
  const path = [];
  let stopped = false;
  function dfs(twist, flip, slice, rem, prevFace) {
    if (stopped || budget.left <= 0) return;
    if (rem === 0) {
      if (twist === 0 && flip === 0 && slice === SLICE_GOAL) {
        if (visit(path)) stopped = true;
      }
      return;
    }
    const h = Math.max(distTS[twist * N_SLICE + slice], distFS[flip * N_SLICE + slice]);
    if (h > rem) return;
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (!faceAllowed(face, prevFace)) continue;
      budget.left--;
      path.push(m);
      dfs(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], rem - 1, face);
      path.pop();
      if (stopped || budget.left <= 0) return;
    }
  }
  dfs(root.twist, root.flip, root.slice, depth, -1);
  return stopped;
}

// Phase 2: IDA* inside the subgroup for a solution of at most `limit`
// moves; returns the move list (actual move ids) or null. Node-capped.
function solvePhase2(state, limit, budget) {
  const path = [];
  let result = null;
  function dfs(cp, ep, sp, rem, prevFace) {
    if (result !== null || budget.left <= 0) return;
    if (rem === 0) {
      if (cp === 0 && ep === 0 && sp === 0) result = path.slice();
      return;
    }
    const h = Math.max(distP1[cp * N_SPERM + sp], distP2[ep * N_SPERM + sp]);
    if (h > rem) return;
    for (let k = 0; k < 10; k++) {
      const m = PH2[k];
      const face = (m / 3) | 0;
      if (!faceAllowed(face, prevFace)) continue;
      budget.left--;
      path.push(m);
      dfs(cpermMove2[cp * 10 + k], epermMove2[ep * 10 + k], spermMove2[sp * 10 + k], rem - 1, face);
      path.pop();
      if (result !== null || budget.left <= 0) return;
    }
  }
  const h0 = Math.max(distP1[state.cperm * N_SPERM + state.sperm], distP2[state.eperm * N_SPERM + state.sperm]);
  for (let bound = h0; bound <= limit && result === null && budget.left > 0; bound++) {
    dfs(state.cperm, state.eperm, state.sperm, bound, -1);
  }
  return result;
}

// Two-phase driver: increasing phase-1 depths (the phase-1 distance never
// exceeds 12), each new phase-1 solution gets a phase-2 attempt bounded by
// the incumbent. Returns the best move list found within the node budget.
function twoPhase(cube, root, lowerBound, budget) {
  let best = null;
  const h1 = Math.max(distTS[root.twist * N_SLICE + root.slice], distFS[root.flip * N_SLICE + root.slice]);
  const seen = new Set();
  for (let d1 = h1; d1 <= 12 && budget.left > 0; d1++) {
    if (best !== null && d1 >= best.length) break;
    // Collect a batch of fresh phase-1 states at this depth, then attempt
    // phase 2 on them in increasing phase-2 lower bound: the most promising
    // states get the expensive optimal phase-2 searches first.
    const batch = [];
    const enumBudget = { left: Math.min(budget.left, 2000000) };
    const enumStart = enumBudget.left;
    enumeratePhase1(root, d1, enumBudget, (path) => {
      const after = applyMoves(cube, path);
      const st = coordsOf(after);
      const key = st.cperm * 100000000 + st.eperm * 100 + st.sperm;
      if (seen.has(key)) return false;
      seen.add(key);
      const h2 = Math.max(distP1[st.cperm * N_SPERM + st.sperm], distP2[st.eperm * N_SPERM + st.sperm]);
      batch.push({ path: path.slice(), st, h2 });
      return batch.length >= 1000 || budget.left <= 0;
    });
    budget.left -= (enumStart - enumBudget.left);
    batch.sort((a, b) => a.h2 - b.h2);
    for (const cand of batch) {
      if (budget.left <= 0) break;
      const limit = (best === null ? 30 : best.length - 1) - d1;
      if (limit < cand.h2) continue;
      const p2budget = { left: Math.min(budget.left, 600000) };
      const p2start = p2budget.left;
      const sol2 = solvePhase2(cand.st, limit, p2budget);
      budget.left -= (p2start - p2budget.left);
      if (sol2 !== null) {
        const total = cand.path.concat(sol2);
        if (best === null || total.length < best.length) best = total;
        if (best.length <= lowerBound) return best;
      }
    }
    if (best !== null && best.length <= lowerBound) break;
  }
  return best;
}

// Full-cube IDA* at an exact bound. Returns { moves } when a solution of
// length `bound` exists and was found, { proven: true } when the whole
// tree under the bound was exhausted (no solution that short exists), or
// { capped: true } when the node budget ran out first.
function idaFull(cube, root, bound, budget) {
  const path = [];
  const epStack = [cube.ep.slice()];
  let result = null;
  let exhausted = true;
  function dfs(twist, flip, slice, cp, ss, rem, prevFace) {
    if (result !== null) return;
    if (budget.left <= 0) { exhausted = false; return; }
    if (rem === 0) {
      if (twist === 0 && flip === 0 && cp === 0 && ss === SLICE_GOAL * 24) {
        const ep = epStack[epStack.length - 1];
        let ok = true;
        for (let i = 0; i < 8; i++) if (ep[i] !== i) { ok = false; break; }
        if (ok) result = path.slice();
      }
      return;
    }
    const h = Math.max(
      distTS[twist * N_SLICE + slice], distFS[flip * N_SLICE + slice],
      distCP[cp], distSS[ss]);
    if (h > rem) return;
    const ep = epStack[epStack.length - 1];
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (!faceAllowed(face, prevFace)) continue;
      budget.left--;
      const mv = MOVES[m];
      const ne = new Array(12);
      for (let to = 0; to < 12; to++) ne[to] = ep[mv.ep[to]];
      path.push(m);
      epStack.push(ne);
      dfs(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m],
        cpermMove[cp * 18 + m], ssMove[ss * 18 + m], rem - 1, face);
      epStack.pop();
      path.pop();
      if (result !== null) return;
      if (budget.left <= 0) { exhausted = false; return; }
    }
  }
  dfs(root.twist, root.flip, root.slice, root.cperm, root.ss, bound, -1);
  if (result !== null) return { moves: result };
  return exhausted ? { proven: true } : { capped: true };
}

// Solve one cube: two-phase first (a safe, short answer), then IDA*
// improvement while the shared improvement pool lasts.
function solveCube(cube, improvePool, cubesLeft) {
  const root = coordsOf(cube);
  const lowerBound = Math.max(
    distTS[root.twist * N_SLICE + root.slice], distFS[root.flip * N_SLICE + root.slice],
    distCP[root.cperm], distSS[root.ss]);
  if (lowerBound === 0) return [];
  // Two-phase search in both directions: forward, then on the inverse cube
  // (its solutions invert back to same-length solutions of the original,
  // through a different search tree).
  let best = twoPhase(cube, root, lowerBound, { left: 6000000 });
  const inv = inverseCube(cube);
  const invBest = twoPhase(inv, coordsOf(inv), lowerBound, { left: 6000000 });
  if (invBest !== null) {
    const mapped = invertSequence(invBest);
    if (best === null || mapped.length < best.length) best = mapped;
  }
  if (best === null) {
    // Should not happen for these shallow scrambles; widen the search once.
    best = twoPhase(cube, root, lowerBound, { left: 8000000 });
  }
  if (best === null) return null;
  // Full-cube IDA* improvement, but only when the incumbent is already
  // close to the admissible lower bound -- otherwise the IDA* tree is
  // astronomically larger than any fair share of the pool.
  while (best.length > lowerBound && best.length - lowerBound <= 4 && improvePool.left > 0) {
    const share = Math.max(200000, Math.floor(improvePool.left / cubesLeft));
    const cap = { left: Math.min(share, improvePool.left) };
    const before = cap.left;
    const r = idaFull(cube, root, best.length - 1, cap);
    improvePool.left -= (before - cap.left);
    if (r.moves) { best = r.moves; continue; }
    break; // proven optimal, or capped: either way, stop improving this cube
  }
  return best;
}

// --------------------------------------------------------------------- main --
buildMoveTables();
buildPhase2Tables();
buildDistanceTables();

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const improvePool = { left: 15000000 };
let solvedCount = 0;
for (const id of ids) {
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = fromFacelets(text);
  let moves = null;
  if (cube !== null) {
    moves = solveCube(cube, improvePool, ids.length - solvedCount);
    if (moves !== null && !isSolvedCube(applyMoves(cube, moves))) moves = null; // never ship a wrong answer
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
  solvedCount++;
}
