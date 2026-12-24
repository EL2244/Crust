# The ledger of the prime design

This code is the companion to [the ledger rules](../../../notes/systems/prime-design-rules.md) and [the rules for transparent coins](../../../notes/systems/prime-transparent-spec.md). `ledger/` is a Rust crate containing the wire format, the txid and sighash, a validator that prunes, undoes blocks and can join late, a mempool, and a payment builder for hosts. The hash, the steps and the prover come from [`prime-measured-costs/rows`](../prime-measured-costs/). It uses the parameters of the design, and requires x86-64 with AVX2 and carry-less multiplication, clang and Python 3. Keys, salts and blinding words come from fixed seeds, and only the masks of real proofs are random.

    sh run.sh          # tests, and the outputs under ideal proofs: a minute
    sh run.sh real     # also with real proofs: a quarter of an hour
    sh run.sh large    # also proves payments of up to 4,095 actions: half an hour
    sh run.sh lean     # also runs the Lean validator, and needs Lean: five minutes

| Module | What it holds |
| --- | --- |
| `tx`, `wire`, `b2` | Transactions, blocks, their encoding and digests (K5, W4, W5, X1–X3, T3) |
| `notes`, `history` | Keys, notes, roots and names (K1–K13, A1, A2); anchors, epoch trees and the window (A5–A8) |
| `coin` | Ids, policies and records, with SLH-DSA and ML-DSA (T1, T2, T4) |
| `validator`, `params`, `mempool` | C1–C9, T5–T10, U0–U6 |
| `proof` | The proof system as two traits. `Recursive` is the real one, and `Ideal` accepts a stamp if its steps ran |
| `archive`, `wallet` | Witnesses for payments from one signer, of any size and on notes of any age, and for merging, cutting and wrapping |
| `sim`, `attacks` | A test chain, an audit of it against P1 and the transparent rules' Theorem (ids and single spend) and Lemma (supply), and the attacks |

## What the rules leave open

Outside its bundle, a transaction has five fields of 4 bytes and two counts, 22 bytes in all. The top of `wire.rs` gives the layout, and that of `b2.rs` the framing of BLAKE2b. A lock below 500,000,000 is a height, and any other is a time, tested against the median time of the last eleven headers. A header commits to its parent, the txids and the auth digests. There is no proof of work or choice of fork. An epoch is sorted at the end of the hold (C3a), when a rule first reads the new entry. A node that joins late tests the stamps' lists against the anchor of every block in the window, and its replay against the tip.

## Outputs

**`attacks.out`.** Every rule is a named check. When a check refuses an attack we delete it and run the attack again, until it is accepted, and the line ends with the properties that the chain then breaks. Attacks that end in `no proof` fail in the steps. Under `[any proof taken]` the proof check is deleted from the start. `[Lean]` marks a case with the name and the verdict of a vector in the Lean model's `NegativeVectors.lean`. With real proofs the output is the same.

Ten checks stop an attack only beside others. Sizes, zeros and repeats are tested for a body, again for its stamp, and in the window. A second coinbase does not spend a held coin, and no id can recur while the other rules hold. The cap on tachygrams lies beyond what 2 MB can carry.

**`lean.out`.** The Lean validator and coin set run on the same blocks, with anchors, names and roots hashed as here. They refuse nothing that the ledger accepts, and accept more only under rules that the model leaves out. Lean reads no signature or proof: it is told whether each record passes, and takes an ideal proof by its header.

**`bytes.out`.** Sizes of serialized transactions and blocks. `compare.py` checks [`bytes.py`](../prime-measured-costs/bytes.py) against them.

**`vectors.out`.** Transactions with their digests, which `digests.py` computes again from the bytes.

**`steps.out`.** Recursive steps before and after approval, for mined payments of 4 to 4,095 actions. Their times with real proofs are in `steps-times.out`.

**`real.out`.** A chain with real proofs, with the times of the middle one of three runs in `real-times.out`.
