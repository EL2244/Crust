# The lattice-node design: prototype

This is the prototype of [the lattice-node design](../../../notes/systems/lattice-node-design.md): the folding scheme, the steps that run on it, a test ledger, a wallet and a signing device. Appendix H of that page describes it.

`bash build.sh` builds into `build/`, and `bash run.sh` writes the `.out` files. Both take a directory and program names, and `JOBS=4` compiles four programs at a time. The build needs x86-64 with AVX-512, g++, clang++, cargo, OpenSSL and GMP. The programs print times, which `run.sh` leaves out of these outputs and [`times/`](times/) stores.

## Layout

- `node/` has the fold (`node.h`, `verifier.h`, `circuit.h`, `kernels.cpp`, `mask_kernels.cpp`), its loose, slim and final forms (`wire.h`, `slim.h`, `seal.h`), the steps (`steps_*.h`), and the ledger, wallet and device. `poseidon_constants.py` writes the hash constants. The field is in [`../../shared/wide-field`](../../shared/wide-field/).
- `slot-kem/` has the delivery KEMs. With wrapped ML-KEM-1024, built on the `ml-kem` crate, an account's addresses fall into eight linkable groups. [The diversified KEM](../../../notes/delivery/lwe-diversified-addresses.md) has unlinkable addresses. It runs at our own parameters, which the page calls L34 and `src/diversified.txt` defines. A toy KEM speeds up fuzzing.
- [`times/`](times/) times the programs and computes the page's tables. [`tests/`](tests/) has further tests, [`fold-check/`](fold-check/) checks the circuit's tables for the theorems of Appendix G, and [`models/`](models/) has small models of the ledger, wallet and relay rules, and counts of costs.

The scripts in this folder need only Python, for example `python3 bounds.py > bounds.out`.

| Script | What it computes |
|-|-|
| `counts.py` | The counts of Appendix A, and the depths, ranks and bits of Appendix B |
| `bounds.py` | The block sizes and refusal bounds of Appendix C (its rows "Pf and Bal" are those with averaging), and the spare tries of Appendix F |
| `signature_bounds.py` | The sizes, probabilities and cycle counts of Appendix D |
| `sync_costs.py` | The figures of Appendix E, from the design's constants and the times in `times/` and `models/` |
| `waits.py` | The heights, waits and relay loads of Appendix F |
| `margins.py` | How far the bits of Appendix B depend on the terms set to 0, the extractor's time and honest work, and some smaller terms of Appendices C, D and E |
| `losses.py` | The losses alongside the bounds of Appendices F and G |
| `randomness.py` | From the stored counts and times, the rate at which a run of a release finishes and the time that true randomness would take |

The code says *node* for a recursive step, *seal* for the final proof, *handle* for a commitment, *index* for an epoch, *stamp word* for the rank, *press* for an approval, *X* for the transparent part of a transaction, and *coin* for a challenge, for the prover's randomness or for a transparent coin. A *row* is a constraint, or a choice of KEM: 0 is a one-time invoice with no KEM, 1 is ML-KEM-1024, 2 is the diversified KEM and 3 is the toy.

## Randomness

Provers' tapes, their keys and the test accounts derive from one seed that the process draws from the operating system (`node/seed.h`). With `FIXED_SEED` set in the environment they derive from constants, which makes a run repeatable and hides nothing. The scripts set it. The seeds of the prover and the signer also hash the running executable, so that two builds never share masks. Byte and attempt counts therefore move slightly between builds and processors. The verifying key does not.

## Build options

| Option | Effect |
|-|-|
| `-DREAL` | Runs the steps on the fold. Without it they run on ideal objects, which carry no proof |
| `-DGAPS` | Profile N. The routing steps go and the sync steps change, so step sizes and counts differ |
| `-DGAPS -DVALTREE` | Profile N+ |
| `-DSTOCK -DSJN=0 -DNXL=18` | The standard signature variant, checked in two Keccak steps and one algebra step |
| `-DSTAMPRULE` | The ranked profile |
| `-DNOCAP` | Drops the challenge cap, a limit on the norm of the fold's challenges (Appendix C). The standard variant implies it |
| `-DLGD=11` | Keeps a deadline under $2^{11}$ blocks past the expiry, as in the specification. The default is two epochs |
| `-DZEROPAD` | Leaves the column pads at zero, in the same circuit |
| `-DNOPAD` | Also removes the pads' checks from the circuit and raises $b_z^2$ to $1.406\cdot2^{42}$. The prover still runs two tests of the padded fold (the joint test and Adm, in Appendix C, column pads), whereas the fold without pads caps each owner's entries separately. The standard variant cannot release without pads |
| `-DHOOKS` | Lets a test read or change what a prover has computed, at the places that `node/circuit.h` lists. A test registers further rules by defining `TEST_RULES` as a file name |

## Programs

| Program | What it does |
|-|-|
| `end_to_end`, `_gaps`, `_stock`, `_stamp` | Prints the size of each step, and runs one scenario from coinbase coins to large aggregates. `_gaps` is profile N+, and `_stamp` skips the large aggregates |
| `options` | Runs the scenario under the environment switches `MODEC` (a service reads the epoch trees), `REBOT` and `RESLIM` (each release and each slim form is forced to a second try), `BYBK` (old notes are found by bucket) and `NOSLIM` (no slim form) |
| `attacks`, `_gaps`, `_stamp` | Runs each scripted attack on the fold, and then again with the checks that stop it deleted, where they have a switch. The second run should be accepted. `attacks_mock` names those checks |
| `mutation` | Edits single words in the inputs of the wallet steps (0 to 15, and 26), on ideal objects |
| `joint` | Runs the sessions of co-payers, and 20 attacks on them |
| `refusals` | Counts refusals of the blinding step on honest inputs |
| `unlink_controls` | Swaps a child's set or raises the rank, with and without the checks that should refuse it |
| `delivery`, `device_costs` | Pays and restores from seed under each KEM, and counts the operations in one approval, as a mean over 300 |
| `fuzz` | Runs scripted attacks on the device and wallet rules, and then random malicious hosts, disks and networks |
| `wallet_chain N`, `gap_files LG2N REPS` | Time a fresh wallet, an aggregator and epoch trees |

Ideal objects do not record whether they were released. So `mutation.out` and `attacks_mock.out` accept an unreleased proof, which the fold refuses in `end_to_end.out` and `attacks.out`. In the lists of sizes, `r` is an object that the joiner receives from a co-payer, and `w` is a maker's part of a joint payment.

`fuzz.out` splits double payments between two counters. `DOUBLE PAY` counts those whose earlier attempt is logged under the id that the retry names, which is the first id that the host finds for that debt. All others are under `unnamed doubles`, even if the log holds the earlier attempt under another id. `fuzz_kept.txt` records, for every rule whose deletion lets no scripted attack win, what covers it.

## Limits

- One process plays every party, under one seed. Nothing is constant-time.
- Transparent coins are signed with ML-DSA-87 under the shared matrix seed (`node/coin_signature.h`), except that `fuzz` uses ideal signatures unless `SIG` or `PM` is set. The wallet and device run at scaled-down constants.
- `Dec` and the test of an evidence file check commitments under one secret random linear functional, drawn once per process. A false commitment passes with probability about $1/p$ per try. For evidence files the specification draws one functional per file.
- The ML-KEM wrapper checks its own randomness by comparing shared keys instead of encapsulating again, which adds a collision term to its bounds.
