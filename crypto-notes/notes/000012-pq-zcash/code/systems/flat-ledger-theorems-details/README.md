# Flat ledger: sizes, small models, the approval proof and ML-DSA rows

These programs go with [the supplement to the flat ledger's theorems](../../../notes/systems/flat-ledger-theorems-details.md), whose sections are S1 to S9. Run each with `python3 NAME.py` in its folder; `NAME.out` is its output. Where a program takes arguments, its first lines or the folder's `run.sh` give them.

## Sizes (`sizing/`)

Sizes are computed from the formats. Times are estimates from assumed unit costs, and the model of the block proof assumes about 50 table entries per hash call.

| Program | Section | What it computes |
| --- | --- | --- |
| `payment_proof.py` | S1 | Parameters, round errors, bytes and hash calls of the six-round wallet proof, and the bound on supply integrity, with ideal oracles, for six and seven rounds |
| `seven_round_proof.py` | S1 | Parameters, round errors, bytes and hash calls of the seven-round wallet proof |
| `block_proof.py` | S2 | The size model of the block proof. The stored output is that of `shapes`, then `leaves` |
| `block_levels.py` | S2 | The round errors of the levels for 16, 128 and 1,024 slots, and of a whole level list, with the most units that a block can need |
| `block_sizes.py` | S2, S4 | Block proof sizes by the length of the list; writes `block_sizes.json` |
| `closers.py` | S4 | A simulation of block provers under Poisson blocks; reads `block_sizes.json` and [the block prover's sizes](../../shared/keccak-block-proof/) |
| `device_proof.py` | S5 | Sizes and bounds when the device proves |
| `joint_time.py` | S5 | The block prover's work on a wallet proof and its approval proof together, from [operation counts](../../quantum-proofs/quantum-ledger-reductions-set/honest-work/) |
| `signer_prices.py` | S6 | Sizes by signer, using `leaf_shapes.py` |
| `wallet_reads.py` | S3, S9 | What column wallets and validating wallets read per day, and what relays carry |

`quorum_seats.py` serves the page on [the flat design](../../../notes/systems/flat-design.md), and computes the sizes for its sketch of shared accounts, in which every payment proves a padded number of signatures.

The hash h is TurboSHAKE256. Output lines named SHAKE256 use the FIPS 202 function in its place.

## Small models (`models/`)

The ledger models have ideal proofs, signatures and KEM, and epochs of a few blocks. A *mutant* is the model with one rule deleted or changed, which shows whether a test can see that rule.

- `eras.py` models epochs and pruning (S3). Its parts are: A, an exhaustive search for double spends; B, upgrades that move the timing; C, forks; D, how long retries stay linked; E, the table of epoch lengths; F, notes moved by a reorganization.
- `ledger.py` runs scripted attacks on our ledger, each with its check in place and deleted (S3). With arguments, it runs random walks of an adversary that holds all keys.
- `release_pattern.py` tests that the equalities among released words follow from the leak in Section 5 of [the flat ledger's theorems](../../../notes/systems/flat-ledger-theorems.md).
- `masked_proof_toy.py` tests completeness, degrees and the rank of the verifier's view for a toy wallet proof.
- `two_round_layout.py` tests the equations of the device's two-round proof (S5) at true size, on 16-bit challenges. It needs numpy.

## The two-round approval proof (`approval-proof/`)

`prover.c` is the device's prover of S5, in portable C that also builds for [the Cortex-M4 emulator](../../shared/cortex-emulator/). `verify.c` is Derive and Check, with the weights built equation by equation, and `test.c` tests the two. `run.py` runs these tests, compares the emulated device's bytes with the host's, counts cycles and RAM, and recovers the secret from two answers on one tape. It needs gcc, numpy, blake3, pycryptodome and what the emulator needs. The prover's tables are indexed by secret data.

## ML-DSA as rows of bits (`mldsa-rows/`)

`rows.py` writes the verification of ML-DSA-44, -65 and -87 as the rows of S6. `test_rows.py` and `test_ball.py` test it against a library and count the rows, comparing ties as integers. `tables.py` traces the rows into circuits, places them on the grid of S1 with the Keccak rows, gives every bit equation an address, checks the form of these tables and evaluates them on bits. `run.sh` runs the three programs on the three sets. They need numpy and cryptography. The keys are random, so the counts by family vary from run to run. The code says *symbol* for row function.
