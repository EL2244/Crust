# Certificates for mutual correlated agreement

These scripts find and evaluate the certificates (m, B, H) of [the short proof of mutual correlated agreement](../../../notes/short-proofs/johnson-correlated-agreement.md). Run each from this folder with `python3 NAME.py`. Its output is stored in `NAME.out`.

`tables.py` computes the page's tables: certificates, bounds, list sizes and query errors for four codes at three thresholds each. It also evaluates the fifth-power bound of [Ben-Sasson et al.](https://eprint.iacr.org/2025/2055) (`exp5` in the output), at the rate parameter (D+2)/n of [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680)'s statement and at the ratio D/n that part 2 of our theorem uses. That comparison and the logarithms are in floating point, and the rest is exact. Finally it tests Lemmas 8 and 9, and rechecks the certificates in `budget.out`.

`budget.py` computes the error of every round for the 26 *shapes*, or parameter sets, of [the wallet proof's system](../../../notes/short-proofs/blake3-leaf-proof.md) that are listed in `shapes.txt`. It does so twice, with the closed form of part 2 and with certificates found by search. The target is 128 bits. One wallet proof and one merge proof aim at 148, which leaves room to add up the errors over a tree of up to 2^19 wallet proofs.

`sh p2.sh` runs [the variant on BLAKE2b-384](../blake3-leaf-proof/hashes) with the page's two codes for profile P2, and prints the size of the proof and the verifier's calls. It needs Rust, AVX-512 and carry-less multiplication.

The search is coarse, so a better certificate may exist. Every certificate that it finds gives a valid bound.
