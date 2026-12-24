# Writing an ML-KEM ciphertext as uniform bytes

An ML-KEM ciphertext does not look like random bytes, because compression makes some values likelier than others. This code rewrites the 1,568 bytes of an ML-KEM-1024 ciphertext as 1,688 bytes that hide the bias, so that a wallet with nothing to send can use random bytes as filler.

As in the Kemeleon encoding of [Günther, Stebila and Veitch](https://eprint.iacr.org/2024/1086), we replace compressed coefficients by random preimages and pack those. The encoding in their paper takes 1,658 bytes and rejects some ciphertexts. Ours never rejects, like a variant in their later Internet-Draft, *Kemeleon Encodings*. For the compression of uniform coefficients, encoded with uniform randomness, our output is within $2^{-182.5}$ of uniform. That is Lemma 1(b) in [Appendix D.2 of the sealed-cell design](../../../notes/systems/sealed-cell-design.md#d2-padded-ml-kem).

That appendix names two functions. *Unc* decodes: it reads 1,688 bytes as uncompressed coefficients and a leftover state, and compressing the coefficients gives the ciphertext. *Lift* picks such coefficients and a state at random for a given ciphertext, and running Unc backward on them gives the encoding.

A *wrapper* uses the KEM to deliver the secret of a payment. The sealed-cell design's wrapper is MK, or MKs when the ciphertext is encoded. [The standard-parts design's](../../../notes/systems/standard-parts-design.md#appendix-d-delivery-on-whole-ml-kem-calls) is KS, plain or *padded*, which means encoded.

| File | What it holds |
|-|-|
| `code.c`, `reference.py` | Unc, Lift and the inverse of Unc, in C and in Python |
| `digits.py` | The constants, hash calls and memory, and the bound of Lemma 1(c) on one ciphertext having two owners |
| `kem.c`, `wrappers.py` | [ML-KEM](../../delivery/trial-decapsulation/) and the wrappers |
| `tests.py` | Round trips, bit flips, statistics of payments and fillers, and attacks on our wrappers with and without the checks that stop them |
| `mutants.py` | Plants bugs in the source and runs a quick subset of the tests on each |
| `bench.c` | Times the steps that the encoding changes, with OpenSSL calls of equal length standing in for the hashes |

`sh run.sh` builds everything, rewrites the `.out` files and prints the timings. It needs GCC, OpenSSL 3 and numpy.

The quick tests catch 66 of the 69 planted bugs, and the other three do not change any output. One removes a correction in the division that our three divisors never need (the last line of `digits.out`). One changes a rounding only for multiples of 4,096, and the number rounded is odd. One skips bytes that always agree in a comparison.

[The leak tests](../../../bench/ct/README.md) cover `code.c`. ML-KEM and the wrappers are not constant-time. The wrappers leave the check of an encapsulation key, the derivation of note keys and the startup self-test to their caller. An identifier hashes a text that specifies the wrapper. The tests here use a short stand-in, and the known answer in `tests.py` is a regression test. With the texts of [the KEM crate](../sealed-cells/kem/), the wrappers give that crate's known answers.
