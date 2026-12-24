# Shorter proofs, made and measured

This folder runs [the recursive design's prover](../../../shared/recursive-proof) on the shapes of [the page on encodings and the split merge](../../../../notes/short-proofs/proof-codecs-split-merge.md) and of [the page on one word per symbol](../../../../notes/short-proofs/folded-row-per-level.md). In the crate `prover`, `codec.rs` is the compact encoding, `word.rs` has steps H and L, and `shorter.rs` lists the registries:

| Registry | What changes from the original variant |
|-|-|
| `compact-81`, `compact-128` | Lemmas L1 to L4 |
| `hl-81` | The same, with the tail HL, and HH for the wide shapes |
| `hh-81`, `hh-128` | The same, with the tail HH, on Johnson folds and on cube-root folds |
| `split-128` | Lemmas L1 to L4, and the split merge, with 18 circuits |

`sh run.sh DIR` lays the circuits out in `DIR` and writes the first six outputs. `sh run.sh DIR times` then writes the last two, in about half an hour.

| File | What it holds |
|-|-|
| [`circuits.out`](circuits.out) | For each circuit: room for calls, calls used, and rows |
| [`child_costs.out`](child_costs.out) | The cost of verifying a mergeable proof inside the block proof's circuit |
| [`lengths.out`](lengths.out) | The encoder's lengths under 5,000 random transcripts, to compare with `wire.out` in the two pages' folders |
| [`chain.out`](chain.out) | The test ledger's scenario, which uses every circuit, with uploads and block proofs encoded, decoded and checked |
| [`faults.out`](faults.out) | Changed bytes of an upload (circuit 11) and a block proof (65) |
| [`solver.out`](solver.out) | Whether the constraints determine every word of the verifier inside each circuit, from the messages and hints alone |
| [`times.out`](times.out) | Two series of times on one core of an Intel Xeon Platinum 8488C, with the registries taking turns, and ratios to the original |
| [`memory.out`](memory.out) | The memory of a wallet that makes one payment |

A time includes the prover's check of its own proof, the encoding of a proof that is sent, and any proof made again because it overran its padded length. Verifying includes decoding. `cargo test --release` also plants a fault in each message of the tails, proves false witnesses, changes each word of an encoding in which positions repeat, encodes a false accumulator, and checks that a parent's constraints fail on a changed child.

In `solver.out` the children are random, so the verifier's checks show as failing rows. The rows whose removal goes unseen compare ranks, which are right in these runs.

The pages leave some orders open. The values of H1 precede the round's own message, and its points are read from word 3 of the challenge on. With groups, the nodes under the root precede the columns. A single tree takes each position from a whole word, after the word with the grinding bits. The encoder sends the columns of a test, and then the missing nodes from the leaves up and from left to right.
