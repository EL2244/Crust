# The cell of the one-proof design

This Rust crate holds what a wallet proof of [the one-proof design](../../../../notes/systems/one-proof-design.md) proves: the relation E of Appendix B, with the values, keys, device and transactions of Appendix D around it. It uses the circuit builder, hashes and signature of [the cell prototype](../../../shared/cell-prototype), and needs what that workspace needs.

| File | What it holds |
|-|-|
| `src/values.rs` | Policies, notes, entries, nullifiers, links, fee gates and items |
| `src/relation.rs` | The relation. One code path checks a witness, writes it out and records the constraints |
| `src/layout.rs` | The circuit file, in the format of [`flat-proof`](../../../shared/flat-proof), with 34 words a block besides the carries |
| `src/keys.rs` | Accounts, and the device with its five steps of approval |
| `src/tx.rs` | Transactions, their bytes and digests, the facts, and the rules on blocks that need no proof |
| `src/wallet.rs` | The host, which builds a transaction and assembles the witnesses |
| `wallet.cpp`, `proofs.sh` | Wallet proofs of such payments, with the prover of [`wallet-proof`](../../../shared/wallet-proof) |
| `shapes.py` | The seeds, grinding and bytes of each shape of the proof (`python3 shapes.py`, output in `shapes.out`) |
| `src/bulk.rs`, `cell.h` | Distinct valid payments for benchmarks, also from C through `libonecell.a` |

The note tree has 57 levels: 24 within a block, and 33 for the height. The item is $`\mathrm{KH}_{\mathrm{agg}}`$ applied to two fixed words, the format's digest and the fact, and two hash calls compute it. The circuit reads the format's digest as a free input, since that digest covers the circuit.

The options of Appendix H are here too: sixteen signature checks, and a cell split into a value proof and an authority proof, which open one commitment to the policies and the span.

## Running it

`sh run.sh` writes `counts.out`, the sizes of the circuits, and `tests.out`. The program `cell` also writes circuit files, witnesses and transactions, applies a block, and times the wallet's steps. Its usage is at the top of `src/bin/cell.rs`.

- `tests/flows.rs` mines honest payments, and compares the pool with the unspent value after each. It finds change from the chain alone and spends it. It also switches off each rule of the validator, the device and accounts in turn.
- `tests/attacks.rs` has 56 attacks on the relation. Each is refused, and is accepted once the check that it names is deleted. Two checks have no attack, because a selector that is not a bit turns on both of its branches. The checks inside the signature have their tests in `sigrows`.
- `tests/file.rs` reads the circuit file back with the independent analyser [`wirecheck`](../../../shared/cell-prototype/wirecheck). It lists the words that no constraint derives from earlier ones, and changes each in turn in three honest witnesses. Only the eight words of the trapdoor's preimage can change alone.

`sh bench.sh test DIR` builds the wallet proof and the options in `options.txt`, and prints `proofs.out`: sizes, honest proofs, flipped bits, and proofs of witnesses with one word changed. It also changes every word of one witness in turn. The prover refuses all but 443, which are the spare words of `counts.out`. `sh bench.sh time DIR` prints the times in `bench.out`.

## Where it stops

Transparent inputs carry their amounts and no signature, and envelopes have the length that [our diversified KEM](../../../../notes/delivery/lwe-diversified-addresses.md) gives at its set L34. They are random bytes, but for the masked values of own outputs. So either output of a cell can be a payment, and the device takes a payment's randomness from the host. Blocks have no bare list, weight cap, rule on issuance or proof of work. The device's screen has only the sums, and every single account has the largest class 2. The signer expands its randomness with keyed BLAKE3, from 32 bytes that follow the rule. The code is not constant-time, and test keys come from small seeds.
