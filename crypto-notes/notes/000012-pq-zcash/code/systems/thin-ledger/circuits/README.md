# Circuits of the thin ledger

This Rust crate implements the circuits of [the thin ledger](../../../../notes/systems/thin-ledger.md) for 256-bit tags, built on [the proof system for BLAKE3](../../../shared/blake3-proof) and on the signature check of [the registry design](../../registry-specification). Turning on an option adds the branches of [the swap](../../../../notes/systems/consensus-checks-swaps.md).

| File | What it holds |
|-|-|
| `hash.rs`, `ledger.rs` | The uses of $h$, and the validators' trees (B.1 to B.4), computed directly |
| `path.rs`, `rules.rs` | Forest paths and proofs of absence; facts, short steps and long steps (B.5) |
| `relation.rs` | The pay, work and fund circuits (B.6) |
| `seal.rs` | Level 6 of the seal, and the validators' side of the batch digest (B.3, B.7) |
| `swap.rs` | Leg, Last and Leg claim |
| `wallet.rs`, `sample.rs` | A wallet that applies the rules outside the circuit, and a history that uses each of them |
| `bin/counts.rs`, `bin/bench.rs`, `bin/tower.rs` | The programs that count hash calls, time the proofs, and time their merges and wraps |

It relies on AVX-512 and carry-less multiplication. `sh run.sh` regenerates the outputs: `counts.out` contains the hash calls of each circuit and the smallest proof shape that can accommodate it, `tests.out` the test output, and `bench_times.out` the one-core times and sizes of proofs and of their merges and wraps. `sh run.sh counts` omits the timings.

Each check of a rule has a name. The tests in `honest.rs` pass the sample payments and swaps through their circuits. Those in `attacks.rs` and `forgeries.rs` assemble complete, signed witnesses that break one rule, and confirm that only the named check rejects each, both in the builder and in the rows handed to the proof system. Those in `seal.rs` do the same for the seal, compare a run with the validators' digest and mutate the words a sealer passes in. Eleven checks have no forgery: six would need a hash preimage of zero (`word.nonzero`, `port.nonzero` of a Load, the empty third place where two triples join), and five follow from other checks (`public.range`, `carrier.range`, `tweak.range` of a work step, and two gates in the seal).

Keys, beacons, salts and proof seeds are fixed test values.

## Encodings

The class of every statement is 0, and a note commitment hashes $rcm$ and $pk$ first, then the value and the asset. A slot occupies one word, with the epoch above bit 48, limiting epochs to less than $2^{15}$ and counters to less than $2^{47}$. A position spends two bits on each base-3 digit of its path, an encoding that preserves order, and a swap's deadline is encoded identically. Mutually exclusive rules share hash calls. Each block continuing a statement is numbered by the outputs yet to come. With the swap, a note received within a unit belongs to asset 0, and a leg claim can occur only as the last long step of a pay circuit.

## Where it stops

The merges and wraps come from the tower of the registry design, whose tweaks allot four bits to the level. That reaches the block proofs, at level 13 or 15, while the covers need the five bits of Section E. Moving from four bits to five changes no count of calls. These merges join level-6 proofs in the same manner as wallet proofs, skipping the state checks that levels 7 to 10 add. The sample ledger inserts batches directly and does not apply the block rules. The circuits are covered by tests, and the code does not run in constant time.
