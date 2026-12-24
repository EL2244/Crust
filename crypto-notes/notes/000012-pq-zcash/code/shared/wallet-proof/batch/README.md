# The batch proof

A batch proves that 1,024 *union slots* accept, each holding the verifiers of two wallet proofs. The protocol is in Sections 5 and 9 of [the page on inner protocols](../../../../notes/short-proofs/tower-inner-protocols.md), and its place in the tower is in Appendix B of [the page on the block proof](../../../../notes/short-proofs/short-tower-block.md).

| File | What it does |
|-|-|
| `union.cc` | joins two programs into the union slot, and two files of records into pairs |
| `schedule.h`, `format.cc` | the schedule of sums and products, and the format file (1,088 bytes) with its digest; `schedule_mutants.py` makes false schedules |
| `slots.h` | runs the slot program on eight records at a time: admission, and the long check on given lanes |
| `stages.h`, `opening.c`, `prove.cc` | the prover; every try puts a fresh salt into a lane that the program does not read, and a number in `SEED` fixes it for the scripts. Built with `-DHOOKS`, it cheats as the tests ask |
| `compile.cc`, `check.c` | the verifier as a slot program (`../../proof-node/batch/leaf_batch_verifier.h`), and a run of it. Built with `-DHOOKS`, the compiler leaves out the check that `DEL` names |
| `decoder.h`, `record.c`, `extract.cc` | the decoder of [the supplement on graded towers](../../../../notes/recursion/graded-proof-towers-proofs.md), and an extractor that walks the record of a cheating prover's hash calls and decodes all four commitment levels |

The Keccak layers are those of `../../keccak-batch`, and the commitment is that of `../../proof-node/batch`. The number of slots, the tiles, the margin and the levels are arguments of `format`. A batch file holds the items, 64 bytes a slot, and then the proof.

## Running

`build.sh` needs AVX-512 with GFNI and VPCLMULQDQ. The scripts take the circuit files, the wallet proofs and a batch as [the ledger's scripts](../../../systems/tower-specification/proofs) write them.

| Script | Output | Contents |
|-|-|-|
| `run.sh FILES RECORDS BATCH [VERIFY]` | `run.out` | sizes, false schedules, admission, cheating provers and flips, with the verdicts of Lean's check; for each of seven checks, a cheat that passes without it |
| `extract.sh` | `extract.out` | decoding at the bounds of the analysis, with counts of products |
| `times.sh` | `times.out` | times on one core and on eight, and memory |

With fewer than 1,024 records, the prover works on the next power of two of slots, which then repeat. It runs on the threads that OpenMP gives it, and takes 5 GB of memory. It aborts if a winning nonce does not fit its field, which for random hashes has probability below 2^-90 in each round. The extractor takes 13 GB.
