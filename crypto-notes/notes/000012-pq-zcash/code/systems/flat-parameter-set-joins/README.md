# Further savings and options for the flat design's format

These scripts compute sizes and bounds for [the supplement to the flat design's format](../../../notes/systems/flat-parameter-set-joins.md). Run each with `python3 NAME.py` in this folder; `NAME.out` is its output. They import the size model from [`flat-counts`](../../shared/flat-counts/) and the bounds from [`ledger-readings`](../../shared/ledger-readings/). The two quantum scripts take several minutes each.

| Script | Section | What it computes |
| --- | --- | --- |
| `tape.py` | 1 | Uploads with the signature's chains on a tape, and the terms of Lemma 6 |
| `eras.py` | 2 | Uploads and validators' storage with epochs of 2^16 blocks, and uploads with finer steps of K |
| `wide_symbols.py`, `wide_symbols_quantum.py` | 3 | Parameters, sizes and bounds with 32-bit symbols |
| `classes.py` | 4 | Estimated uploads for 4, 8 and 16 inputs, and for epoch trees that are keyed from a later epoch |
| `wide_commitments.py` | 5 | The classical bound with 61-byte commitments |
| `side_cells.py` | 6 | The quantum bound under heavier loads and at small probabilities |

The prototype of the tape and the probability that a signature does not fit are in `payment-build` and `signature-tape`, under [`shorter-proofs-priced`](../../short-proofs/shorter-proofs-priced/).

## Reading the bounds

A figure is log2 of the work (classical) or of the queries (quantum) at which a bound reaches a given probability. Oracles are ideal. The classical figures use the designers' claim for TurboSHAKE ([Bertoni et al.](https://eprint.iacr.org/2023/342)). Sets U and C, and keyed trees, need the further assumptions stated on [the format's page](../../../notes/systems/flat-parameter-set.md).

In the classical outputs, a pair is the figure at 1/2 and at 2^-20. `early` is the basic extractor of that page's Theorem 1, and `late` is the late one. In `wide_symbols.out`, the `P` and `C` after set A's figures are two other ways to value collisions (the designers' stated strength alone, and the birthday bound at every amount of work), and set C is labeled `29-31 B`.

The quantum outputs evaluate that page's Theorem 2, which carries Theorem E of [the page on set W](../../../notes/quantum-proofs/quantum-ledger-reductions-set.md) to the format. They use these labels.

| Label | Meaning |
| --- | --- |
| `K` | Clause (a) of Theorem E: inflation, double spends and altered payments |
| `KL` | Clause (b), which adds theft, loss and freezing, without the term for the signer and the KEM |
| `R`, `Y`, `M`, `D` | The hash bounds of Section S20 on the page on set W, where `D` is M₂ |
| `caps` | The standard load |
| `u64`, `u512` | 64 or 512 units per step |
| `s28`, `s26.6` | 2^28 or 1.5 × 2^26 steps per transaction |
| `layers` | log2 of queries times depth, at depths 2^32, 2^40 and 2^48, on Y and then M, at 1/2 and at 2^-10 |
| `t`, `b`, `cm` | Columns opened, grinding bits in the first six rounds (`b_1` for the first alone), and bytes of a commitment. Rows with 32-bit symbols grind 19 bits and have 60 bytes unless they say otherwise |
| `keyed`, `wide` | Keyed or unkeyed epoch trees |
| `floor` | log2 of the least value of the bound |
| `-` | The bound exceeds this probability at 2^33 queries or fewer |
