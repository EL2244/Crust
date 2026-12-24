# Terminals for the recursive design

This folder applies [the terminal](../README.md) to the block circuit of [the recursive design](../../../../notes/systems/recursive-design-specification.md), in that design's 81 kB variant. Its code implements the terminals described in Section 3 of [short hash-based proofs](../../../../notes/short-proofs/short-hash-proofs.md). The program layer imports the block circuit and is unmasked, and the suffix's salt is zero, so a proof can be linked to the proof that it verifies. The accumulator is sent as it stands, at 1,320 bytes, or else the twelve suffix rounds of Section 5 of [the terminal's options](../../../../notes/short-proofs/terminal-proof-dials.md) move it to a short point, at 178 bytes.

## Running it

The input is a folder DIR holding the circuit files `c.ID`, the block file `k`, the registry key, the ledger's tag block, a list of payments and some assignments of the block circuit. [`circuits.sh seeded DIR`](../../../shared/recursive-proof) writes the circuits, and `close-input inputs DIR 20` and `close-input forge DIR DIR/forged`, found in [the commit-first proof's `block/`](../../commit-first-block-proof/block), write the rest.

    bash ../build.sh terminal compile-seal compile-seal-hooks check-seal-import master-table
    bash prepare.sh DIR
    bash run.sh DIR
    bash tests.sh DIR
    bash times.sh DIR

- `prepare.sh` writes the master table and the two programs, `sent` and `suffix`. At random points it compares each entry of the table with the circuit files. It also recomputes the registry key and verifies that each program implies the block circuit, its header and the suffix.
- `run.sh` proves these blocks under each of the four shapes `../shapes/recursive-design-*-layers-*` and prints the lengths, with the accumulator or the suffix's points counted in them. This script and the two after it also accept other shapes' names as extra arguments. The twelve-round shapes require `build.sh terminal-twelve terminal-twelve-128`, and the shortest ones run for minutes and use up to 25 GB.
- `tests.sh` offers three files that must be refused, flips bits and runs cheating provers. It flips a single bit in every half word of the program's input. All but two of these flips break some constraint, and those two both land in padding. The false accumulator is taken from a forged block, proved under a child circuit with some constraints deleted. In the controls, the program omits one of the suffix's checks. The terminal then accepts the cheat, and the import check refuses that program.
- `times.sh` measures the prover and the check. Since it begins from the assignment, its figures do not include the rerandomization or the filling of the block circuit, and `close-input` times those. The decision of an accumulator is a step in every check, and `bin/master-table time DIR/tables 50` times it.

Each script's output is in the `.out` file of the same name. `tests-twelve.out` has `tests.sh DIR twelve-rounds-fast`, and [`lengths/compare.out`](../lengths) has the lengths and times of the twelve-round shapes.

## Files

| File | What it holds |
|-|-|
| `master_table.h` | The master table of 54 variables: its value at a point, which decides an accumulator, and the prover's side of the suffix rounds |
| `master_table.cc` | `bin/master-table`, which writes the table from the circuit files, checks it and times it |
| `check_key.py` | The registry key from the files. It needs numpy and blake3 |
| `move_counter.py` | A block circuit with a call in the suffix's rank, for the tests |

The suffix rounds take 5, 5, 5, 4 of the row bits, 5, 4, 4, 4 of the block bits, 4, 4 of the word bits, and then the matrix and the id. Each grinds 18 bits. Their calls have rank 40 in the counter, and are numbered.
