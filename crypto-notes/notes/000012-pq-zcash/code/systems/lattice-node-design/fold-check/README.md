# Checks of the fold's circuit against its text

These programs belong to Appendix G (slim form), Section 3 of [the lattice-node design](../../../../notes/systems/lattice-node-design.md). They check Condition (T) on the tables that the prototype's setup records, and compute the section's numbers.

`bash run.sh [DIR]` builds into `DIR`, by default `../build`, and writes both `.out` files in about five minutes.

| File | What it does |
|-|-|
| `tables.cpp` | Reads the recorded circuit with plain loops. `structure` checks the layout and compares the decider's routines with plain ones. `cases` solves the constraints from their free variables and prints the values. `without K` deletes check number K first, in the order of the labels in `../node/circuit.h` |
| `verifier.py` | Recomputes every remaining equation from the free variables, with the weights tabulated row by row from the section's tables, and compares |
| `bounds.py` | Degrees, errors, ranges and the terms of the hiding bound |

`tables.out` covers the default profile with and without the challenge cap, profiles N and N+, the ranked profile, and the standard variant with residue evidence and in profile N+. The builds have epochs of 16 blocks, which changes only constants in the rules. In its random cases a `?` marks a bit that is left as a random element. A slot is compared in full when its flag is 1 and its child's `mb` is a bit.
