# The steps above a batch

These programs turn batches of wallet proofs into the block proof of [the one-proof design](../../../../notes/systems/one-proof-design.md), as in Appendix B from "The recursive step" onward. The prover, and the verifier written as constraints, are those of [`proof-node`](../../../shared/proof-node). The batches come from [`wallet-proof/batch`](../../../shared/wallet-proof/batch). This folder adds the programs, the registry, the close and the validator.

| Format | Rank | Runs | What a run does |
|-|-|-|-|
| `cut4`, `cut16` | 2 | 4, 16 | Verifies a batch of 128 or 1,024 slots, and cuts its list |
| `product` | 3 | 32 | Verifies a `cut16`, and multiplies its fingerprints |
| `merge16`, `merge256` | 2, 3 | 16, 256 | Verifies a large batch, or a `merge16`, and exports the digest of its statement |
| `list` | 3 | 256 | Cuts the 16 lists under a `merge16` |
| `join` | 4 | 1 | Verifies a `merge256` and a `list` on the same digests |
| `class1` to `class4` | 5 | 1 | Verifies a `cut4`, `cut16`, `product` or `join`. The four are padded to one shape |
| `universal` | 6 | 4 | Verifies a class of the prover's choice, live or dead |
| `block` | 7 | 1 | Verifies the universal step and opens $Cm$, under masks |
| `cover` | 8 | 512 | Verifies a block proof |
| `link`, `history` | 9 | 2 | Chain digests over block proofs, and merge two ranges |

A block proof has room for $4\cdot 256\cdot 16\cdot 1024=2^{24}$ items. Unused runs and parts are dead copies.

## Files

| File | What it holds |
|-|-|
| `compile.cc`, `history.h` | The programs |
| `types.h` | The rules for a well-typed registry, tested whenever a format is loaded |
| `step.c`, `native.h` | The prover and checker of one format, and the validator, with the fingerprint and its challenge |
| `registry.py`, `shapes.txt`, `shapes.py` | Setup, the levels of each commitment, and a search for them |
| `close.py`, `history.py` | The block prover's two passes; covers and history proofs, with their readers |
| `build.sh`, `tags.h`, `native.c`, `program.py` | The build, the tags of digests, and what the scripts use to call `native.h` and read programs |
| `cheats.h`, `gates.c`, `setup.c`, `shapes-test.txt`, `shapes136.txt` | Helpers and shapes for the tests, checks and options below |

## Running it

The code needs gcc, Python 3 and AVX-512 with GFNI and VPCLMULQDQ. `bash ../run.sh DIR setup` builds everything, compiles the registry in `DIR`, and makes 4,096 payments and two batches. Each script below takes that folder, and its output is in the `.out` file of its name. `bench.py` also takes `DIR/all.rec large`, and `large.py` the numbers of batches and provers. `bash checks.sh DIR` runs the tests and mechanical checks, in about six minutes on eight cores. Times are for one core of an Intel Xeon Platinum 8375C.

| Script | What it gives |
|-|-|
| `registry.py`, `levels.py` | The size of each program, and the errors of Lemma B8 at every level, in exact arithmetic |
| `bench.py` | Sizes and times of batches, merges, closes and validation |
| `large.py` | One block of about 390,000 distinct payments, with provers side by side |
| `options.py`, `terminal.sh` | The cover, the history proof, the shorter block proofs, and round errors of $2^{-136}$ in the steps |
| `test.py`, `history_test.py` | Honest runs, flipped bits and cheating provers. Each check is deleted in turn, and a proof that it refuses then passes. Ill-typed registries are refused |
| `gates.py` | The gate tables force BLAKE3, by propagation over symbols (Lemma B1) |
| `slots.py`, `census.py` | The mechanical checks of Theorems B7 and B11, with mutants |
| `pads.py` | The conditions on the block proof's program under which its masks hide |
| `lean.sh` | Lean's own tests of the formats, from [`lean/systems/one-proof-design`](../../../../lean/systems/one-proof-design). They do not cover the cover's first code, of length $48\cdot 2^{17}$. The script also prints the list of levels that the kernel tests, and compares it with the stored one |
| `refusals.py` | The probability that an honest prover has to start again |
| `layout.py`, `setup.cc` | Hypothesis H4 on the calls of honest proofs, and the test that the setup calls are not bad |

The code says *row* for a constraint, *unit* for 1,024 hash calls or 8,192 hints, and *packed* or *plain* for the two forms of the hash layers. Builds that end in `-hooks` have the switches for tests, and `cheats.h` has the cheating provers.

For most deleted checks, what passes is an item or a range of blocks with no proof behind it. Four show less. Without the bits in $cd$, two lists pass under one $Cm$, and a forged item would need a subset of slots with a given product in $\mathrm{GF}(2^{256})$. Without the test of $Cm$, any $Cm$ passes. In a history proof, a child may then have a depth of 33 bits or name another format.

## Where it stops

The setup test reads the types that the compiler records, so a program with a check left out passes it. The last verifiers have to be fixed by their digests, which `reg.txt` lists, and these fix the programs below them. The block prover draws its masks from BLAKE3, keyed by fresh bytes, an optional secret, the format and the witness. The salt, shift and key of $Cm$ come likewise from fresh bytes, the secret and the top digest. It tests its challenges before it releases the proof. Proofs pass between the provers as files, and the code is not constant-time.
