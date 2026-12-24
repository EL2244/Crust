# Counts for the flat design's format

These scripts compute sizes and bounds for [One format for the flat design, at three digest lengths](../../../notes/systems/flat-parameter-set.md), by evaluating the formulas of that page. F1 to F9 are the rules of the format in its Section 1.

Run each with `python3 NAME.py` in this folder; `NAME.out` is its output, and the comment at the top of a script explains the columns. Most of the counts import [`flat-counts`](../../shared/flat-counts/) and [`ledger-readings`](../../shared/ledger-readings/), and `ladder_scalars.py` needs numpy. `quantum_cells.py` takes a few minutes, and the others a few seconds.

| Script | What it computes |
|-|-|
| `exact_tuples.py` | The errors of [the random-modulus test](../../../notes/short-proofs/random-modulus-rows.md) for the wallet proof's two parameter tuples (rule F4), in exact arithmetic |
| `uploads.py` | The size of a wallet proof and the work of checking it, by set and signer |
| `multiplier_baseline.py` | The same for the wallet proof of set W, with the layout savings |
| `classical_cells.py` | The classical work at which the bounds reach 1/2 and 2^-20 |
| `chained_cells.py` | The same with oracles built from chained BLAKE2b calls (rule F9), beside the figures for ideal oracles |
| `quantum_cells.py` | The quantum bounds, with four choices of ideal values for the hash |
| `ladder_scalars.py` | Floating-point checks of Lemma (ladder) and Theorem (ladder entry) in Section 3, on a sequence of quantum tests of growing length |

W is the set sized for the quantum bounds. Sets A, U and C have digests of 59, 40 and 29–31 bytes. Among the signers, 128f and 128s are SLH-DSA sets, and S0, A18 and S18 are sets of [our signer](../../../notes/signing/hash-signer-many-keys.md) on the ledger's hash.

The size of each signer's circuit is an input, in blocks of 64 strips. For ML-DSA the blocks and the signature bytes come from the layout in [`mldsa-rows`](../flat-ledger-theorems-details/mldsa-rows/), for Section S6 of [the ledger's supplement](../../../notes/systems/flat-ledger-theorems-details.md), and "+1" allows one more block.

The bounds are for ideal oracles or, in `chained_cells.py`, an ideal model of BLAKE2b's cipher. The classical ones value collisions by the security claim of [TurboSHAKE](https://eprint.iacr.org/2023/342). Sets U and C extend that claim to multi-collisions, and keyed trees take the page's Assumption KT.
