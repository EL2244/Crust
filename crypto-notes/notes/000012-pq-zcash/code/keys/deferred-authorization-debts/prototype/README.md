# The prototype with debts

This Rust crate runs Section 7 of [Signing after proving, with recursive proofs that carry debts](../../../../notes/keys/deferred-authorization-debts.md). It builds two registries of circuits on [the recursive design's proofs](../../../shared/recursive-proof), in their 81 kB variant. One has the hidden signer alone. The other adds debts, with leaves from [the ring proofs](../../../shared/ring-proofs) and rows from [the shifted keys](../../../shared/shifted-keys) (scheme 2). In both, the hidden signer is [the 17 kB one](../../../../notes/signing/stateless-hash-signer.md), and seats count in rising order.

| Id | Circuit | What it does |
|-|-|-|
| 8, 9 | `null`, `sgx` | Count hidden signatures. With debts, `sgx` carries the debts of its count |
| 11 | `rl` | Counts a last signature, authorizes up to 16 groups, joins, adds debts, and lifts |
| 14, 12 | `lk`, `lj` | The link leaf for one key, and the step that counts its seat under a new debt |
| 15, 13 and 21, 22 | `ra`, `rj` | Row leaves for 2 and 4 rows, and the steps that pay from them |
| 24, 23, 20 | `ra`, `wq`, `jn` | A row leaf for 32 rows, a step that passes its list on, and a step that pays from such a list |

The other circuits are the recursive design's, with the new ids allowed as children. Every step that hides has the simulation trapdoor in its frame, so `rl` is laid out without its own.

The relations are not written in Rust. [A Lean program](../../../../lean/keys/deferred-authorization-debts/tools) prints them from the text that the theorems read, together with the check of the hidden signature and the hashes around the ring regions. Its output is stored in `parts.tar.xz`.

| File | What it holds |
|-|-|
| `hidden.rs`, `device.rs` | The hidden signer; devices, exports, draws, rows and dummies |
| `registry.rs`, `steps.rs` | The registries and their layout; the witnesses of the steps and leaves |
| `provers.rs` | The real prover, and an ideal one that evaluates the printed relations |
| `host.rs` | Check, and the sequences of steps that pay, link, update, merge and seal |

## Running it

The code needs what the recursive design's needs. `sh run.sh DIR` takes about 25 minutes and 2 GB of disk, and writes the first five files. `sh checks.sh DIR` then needs Lean and 8 GB of memory. `cargo test --release` tests the hidden signer and compares a 2-of-3 account with the one in Lean's `PrototypeAccount.lean`.

| Output | What it shows |
|-|-|
| `circuits.out` | The hash calls of each circuit, against its room |
| `flows.out` | Each operation with real proofs: its steps, its bytes and the verdict of Check |
| `thefts.out` | A thief with one seat of a 2-of-3 account aims a theft at each of 30 checks: 1 to 39 and 43 of Lean's `StepsAndDeletableChecks`, less the ten named under Limits. All fail, with ideal proofs, with real ones, and with a prover that goes on when a constraint fails, whose eight attempts the verifier refuses. With ideal proofs, each succeeds once its check is removed. Further thefts are aimed at Check |
| `controls.out` | For the 26 checks that are rows of a relation, all but 37 to 39 and 43, the circuits are laid out without the check, and the theft succeeds with real proofs |
| `times.out` | Medians and fastest runs on both registries, taken in turn on one core of a Xeon Platinum 8375C |
| `checks.out` | Lean's check of the circuit files. It passes on both registries, and fails on each circuit from which a check was removed |

## Limits

The check covers each circuit's frame and the kinds of its children, and the relations of all circuits but `val` and the four for caches, which [the recursive design's check](../../../../lean/systems/recursive-machine-checks) covers in its own registry. It does not read the verifiers, the history proof's included, the fold or the ring regions, nor that the words which a leaf hashes are the region's. The checks numbered 3 to 7 and 10 to 12 are wires, which cannot be removed from a relation, and 19 and 20 belong to the trapdoor in `rl`. Claims on the ring matrices are folded together with the others, not split. Hosts draw from a seeded generator and keep no tokens, and a device recognizes an account by finding its own seat in it.
