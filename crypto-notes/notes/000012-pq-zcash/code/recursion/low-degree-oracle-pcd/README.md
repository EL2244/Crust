# Proof-carrying data in a low-degree oracle model

This is the prototype of [the page on proof-carrying data at any depth](../../../notes/recursion/low-degree-oracle-pcd.md), with the scripts behind its figures. The prototype's recursive step verifies two or four proofs of itself. Its circuit computes no hash: the hash calls are checked along curves, and leave one claim for the parent.

The polynomial of TurboSHAKE128's first 11 nonlinear layers stands in for the oracle. That is a heuristic, and the bits that the scripts print are for the ideal oracle.

## Running

On x86-64 with AVX2, `bash build.sh two` and `bash build.sh four` build the two formats. Then `bash run.sh NAME [layers] [threads]` runs one test, writes its `.out` file and fails if a cheat passes or an honest proof is refused; `run.sh` lists the names. A step takes a few seconds with AVX-512 and GFNI, and six times as long without. Fewer than 11 layers, down to 6, lower the degree and make a test quicker, and each output gives its count. At most 64 threads are used. Provers draw fresh randomness, so a few counts vary between runs.

`bash run.sh bench_times` times each kind of step on one core. The Python scripts run with `python3 NAME.py` in their own folder.

## Contents

| Files | What they do |
|-|-|
| `gate/` | Computes the two committed polynomials of the curve step. `gate/test 5 108 24 3 1 0 2` checks them at random points, and `gate/test 11 112 5 3 16 0 1` does so at the prototype's degree on 16 threads. The sixth argument picks the code: 0 for the fastest, 1 for AVX2, 2 for a slow reference. Each run also compares the hash with TurboSHAKE128 |
| `node/` | The prover, the verifier, an extractor and a small ledger. `tests` runs trees, chains, cheats on mergeable and final proofs and on single checks of the relation, the extractor, payments and block rules |
| `node/bench`, `queries` | Times of the steps; rounds of a proof and its queries on the cube |
| `checks/plain_verifier`, `dump_index` | A scalar verifier for the two-child format, run on dumped mergeable and final proofs |
| `checks/coin_calls`, `layout` | Trace the words of a child's challenges into its parent, compare the layout with the circuit's list of operations, and compute the rank of the verifier's view |
| `checks/join_cheats`, `list_cheats` | Cheats on joined payments, lists, accumulators and challenge words, and a scan of memory after a payment |
| `costs/round_errors.py` | The error of each round, the probes and the grinding queries, for the four formats |
| `costs/queries.py` | Oracle queries of the prover, the simulator and the verifier |
| `costs/classical_bits.py`, `ledger_bits.py` | Bits for extraction, supply integrity, spend authority and privacy |
| `costs/prices.py` | Times for a block and for old notes, from the times of single steps, and for the signing device, from [the cycles of a hash](../../shared/device-kit/calls.out) |
| `costs/scales.py` | The cube of a merge's points off the cube, the bounds of Theorem 8 at a given field, and the grinding that the curves would need for an error of 2^-256 |
| `toys/` | Tests over small fields of the locator and its listing (Lemma 1), bit planes, the rank rule (Lemma 2) and the bare game (Theorem 6) |

A *cheat* is a dishonest proof that should be refused. Its *control* deletes the check that should catch it, to see whether it then passes. The count of *false rows*, or violated constraints, is refreshed only when a cheat forces the prover to go on, so the lines of honest proofs repeat the last count. The code says *coin* for a challenge, *node* for a recursive step, *slot* for a side, *terminal form* for a final proof, and *lane input* for public coins that fund a payment and may be used only once.

## Limits

The block rules are only part of a validator. The extractor reads only queries on the cube. Signing keys, notes, the ledger and the key for the prover's randomness come from a generator with a fixed seed in `node/ledger.h`, and memory is erased only in part.
