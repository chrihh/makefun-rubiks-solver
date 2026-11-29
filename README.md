[![make.fun · rubiks-cube-solver-01-run-20261129](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/chrihh/makefun-rubiks-solver/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/chrihh/makefun-rubiks-solver/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)

# makefun-rubiks-solver

A Rubik's Cube solver written from scratch in a single dependency-free
`main.ts` (plain JavaScript, run with Node's type stripping). It reads each
`cube.txt` (54 facelets, Kociemba order U,R,F,D,L,B) from the input
directory and writes a `solution.txt` of half-turn-metric moves per cube.

## How it works

- **Cubie model.** Corners/edges with permutation + orientation, composed
  exactly as the bounty spec defines; every solution is re-applied to the
  model and verified solved before it is written out.
- **Coordinates and tables, built at startup.** Twist (2187), flip (2048),
  slice combination (495), corner permutation (40320) and slice-sorted
  (11880) move tables, plus BFS distance tables: twist×slice and flip×slice
  product tables, corner-permutation and slice-sorted tables, and the two
  phase-2 product tables (corner-perm × slice-perm, UD-edge-perm ×
  slice-perm).
- **Two-phase search (Kociemba-style).** Phase 1 enumerates states of the
  subgroup <U,D,R2,F2,L2,B2> at increasing depth; candidates are attempted
  in increasing phase-2 lower bound, each with an optimal IDA* phase-2
  completion bounded by the incumbent. The whole search runs twice — once
  on the cube and once on its inverse (solutions invert back to the same
  length) — and a full-cube IDA* with the admissible table heuristics
  polishes incumbents that are already near the lower bound.
- **Deterministic.** All budgets are node counts, never wall-clock reads,
  so repeated runs produce byte-identical output.

On the kit's practice set it solves all 10 cubes (mean 19.9 moves against
pars of 14–16) in about 10 seconds total; on 100 fresh random 16–18-move
scrambles it solved 100/100 with a mean of 19.3 moves, worst case 22.

## Running

The harness runs `node main.ts` with the input/output directories given by
`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` (defaults `/input`, `/output`).

## License

MIT — see `LICENSE`.
