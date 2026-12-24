# Packed delivery: the batch argument and three cores

This C++ program goes with [Lattice building blocks](../../../../notes/delivery/lattice-building-blocks.md). It implements Pack, the batch argument of Appendix A, and the cryptographic cores of finish-then-sign, sign-then-finish and the clue, at the page's parameters. It needs GCC, an x86-64 processor with AVX-512, and BLAKE3's C sources, whose folder the variable `BLAKE3` names. It is not constant-time. Keys, seeds and payments in `test` and `bench` come from a fixed stream.

    BLAKE3=path/to/blake3/c sh run.sh

This builds the programs `test` and `bench`, and writes their outputs. It takes about five minutes and up to 12 GB of memory.

- `test` runs each scheme honestly, and then plants faults: false witnesses pushed through the prover, altered arguments, false replies and entries, and finishes moved to the edge of decoding. Its output is [`test.out`](test.out), which names the check that refused each false argument.
- `mutate.py` drops the checks of verifiers, hosts and readers from a copy of the program, one at a time, and names the first test that then fails. It runs as `python3 mutate.py`, with `BLAKE3` set, and takes about 35 core-minutes. Its output is [`mutate.out`](mutate.out).
- `bench` fills a batch with real payments, and prints the size of the argument and the times on one core. Its output is [`bench.out`](bench.out). Sizes repeat exactly, and times depend on the machine. Reading includes the verification of the argument and the key-free check of every cell. For the clue, the size counts the elements $B_0$ less the shared elements $U$, and reading is the test Near.

| File | What it holds |
|-|-|
| `field.h` | The prime field, its extension of degree 6, and tables over it |
| `hash.h` | Oracles with separate domains, output streams and Merkle trees |
| `ring.h` | The ring, splits into digits, and Pack |
| `argument.h` | The transcript, commitments, sumchecks, grand products and the opening |
| `record.h` | The record relation, with prover and verifier in one procedure |
| `flows.h` | Finish-then-sign and sign-then-finish, with Rules D4 to D6 |
| `clue.h` | The clue with one, two or four colors, with Rules D1 and D4 |
| `gauss_table.py`, `gauss_table.h` | The table for the noise of sign-then-finish, and the script that writes it (needs mpmath) |

Notes, diversifiers and addresses are small stand-ins for those of the sealed-cell design, with the same tests. Signatures, the ordinary ciphertext and the block hash are inputs from the ledger, and appear here only as digests or as the caller's duty.
