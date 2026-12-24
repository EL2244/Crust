# Code for the fee note as a channel

These programs go with [the fee note as a channel](../../../notes/wallets/fee-note-channel.md). They need Python 3 with numpy, and `NAME.out` is the output of `NAME.py`.

In the code, a *baton* is a channel note, a *press* is an approval, *thin* and *fat* payments are short and long ones, a *cell* is a group, a *place* is a position, a *file* is an epoch tree, and *advice* is saved state. A *mutant* is the protocol with one rule switched off or changed, to see whether a test notices.

## price: the costs of Section 6

| File | What it computes |
|-|-|
| `model.py` | Bytes per payment and payments per second |
| `curves.py` | MB per day for the wallet, its variants and the baseline wallet on three layouts, with restores, cache and junk, on the model in [shared/wallet-reads](../../shared/wallet-reads) |
| `own_tag.py` | The cost of the optional own tag |
| `bound_terms.py` | The values of the terms in H3, Lemma 6 and Theorem 5, the rates under caps on groups, and the time for trials in a restore and under full blocks |
| `trial_kernel.c` | The speed of tag trials with AES-256 and keyed BLAKE3. Its first comment has the build command |

## leak: tests of the leak function of Section 5

`term_model.py` runs the protocol on symbolic terms, beside its leak function on names. `sh leak/run.sh` writes all the outputs.

| File | What it tests |
|-|-|
| `search.py` | Random plays. DIFF counts those in which the code and the leak function disagree, MISS those with equal leaks and different views, and BAD those in which a change of values or orders moves the view |
| `traces.py` | Directed pairs of plays, and whether their views differ |
| `closed_forms.py` | Sync, locks and the counts of reads, against closed formulas |
| `order_law.py` | The distribution of views over all orders of two plans |
| `class_links.py` | How often tag keys link addresses, the bits per list item, and how often a later payment is long |

The model has toy sizes: groups of 3, epochs of 2 blocks and 3 tag keys. Its KEM is ideal, with ciphertexts that hide their key, except under the mutant `ctkey`. It does not cover distributions over randomness, padding, fake headers or the finding of mints. The tests notice the mutant `statr`, which gives all notes of a channel one $rcm$, only in combination with `statnk`, which does the same for $nk$, since a note's words read both values. They do not notice when the leak function omits what a payee knows of a watched channel note (the item `watch`) or the evidence in a request to the device (`ev`).

## prototype: the protocol on bytes

`ledger.py`, `payment.py`, `wallet.py`, `server.py` and `trial.c` hold the ledger, Check, Sync, Send and a server that may lie. Parameters are toy, and proofs, signatures and private reads are ideal. Bundles have a single payer, there are no mints or ranges, and the code is not constant-time.

`bash prototype/run.sh` builds everything and writes the outputs. It needs blake3, pycryptodome, clang and the LLVM tools. The protocol derives its encapsulation randomness, so the prototype calls the private methods `_encaps` and `_decaps` of `Crypto.PublicKey.MLKEM`. Where those are missing, any implementation of FIPS 203's internal, deterministic algorithms can stand in.

`directed.py`, `hostile.py` and `memos.py` give bundle sizes, directed traces with mutants, bit flips, and fuzzed rows and memos. `simulate.py` plays random traces. In its output, counters that start with an underscore tally payments and refused moves, and any other counter is a flag. The tally `list index o` counts moves that ask a wallet for more notes than it knows of. No test here detects the mutant `anyht`, which accepts a row from a height other than its head, because the wallet stores pairs by height and the pair that it asked for stays owed. In the Lean games the mutant of that name also stops owing the pair and is detected. One random trace without the send session raises the flag `cap`, for a payment that is refused or not mined, after other software spends a channel note.

`device.c` is the device's check in C. `device.py` compares it with the Python, and `cycles.py` counts its cycles on a model of a Cortex-M4. Nine of the 1,500 bit flips in `device.out` pass. They all fall in the public balance or the transparent input's identifier, which the device hashes into the transaction identifier, so each makes a request for a different transaction.
