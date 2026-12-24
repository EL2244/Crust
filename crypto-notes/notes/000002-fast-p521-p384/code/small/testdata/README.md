# Test vectors of our [C and Rust implementations](../README.md)

The files hold published vectors (NIST, RFCs, Wycheproof), edge cases and slow inputs for the [inversion](../../../writeup/07-inversion.md) by divsteps. Apart from slow.txt, each case is a single hex line ending in the expected answer (`reject` means refused, `inf` means no result). The formats of these lines are listed in tests/vectors.c. model.py, a plain Python model of P-384 and P-521, recomputes every answer and compares it with the file; `python3 model.py *.txt` takes several minutes.

| file | origin |
|---|---|
| nist.txt | NIST CAVP (FIPS 186-3 ECDSA, SP 800-56A), works of the United States government, taken from the Python package cryptography_vectors, version 50.0.2. |
| rfc.txt | RFC 6979 A.2.6 and A.2.7, RFC 5903 8.2 and 8.3, and the key pairs of DHKEM(P-521) in the RFC 9180 vectors; copyright IETF Trust and the authors |
| wycheproof_*.txt | Project Wycheproof (C2SP), copyright The Wycheproof Authors, Apache License 2.0 (LICENSE.wycheproof), taken from version 0.7.0 of the crate wycheproof |
| edge_*.txt | inputs chosen to exercise the edge cases named in the first line of each file, with answers computed by model.py |
| slow.txt | numbers without answers, found by search, for the tests of the inversion: sixty, of the kind that [slow_fixed.cpp](../../../proofs/tools-divstep/slow_fixed.cpp) finds, need many divsteps for one combination of modulus, $p$ or $n$, and [divstep rule](../../../writeup/07-inversion.md#divsteps) (the half-delta rule, whose counter starts at 0, or the period-three rule, whose signs repeat every three steps), and two reach an extreme case of the inversion's last reduction modulo $p$ or $n$ |

convert.py generates the first three kinds from the two packages named above. The RFC 5903 cases are hard-coded in the script, which also recomputes the RFC 6979 nonces.

tests/vectors.c records how many cases each file must run (tests/number_test.c does this for slow.txt). It skips points in encodings that the C implementation's interface does not support. It runs the mul lines ([k]P for a given point P) as ECDH, comparing only x. For base lines ([k]G), mul lines and ecdh lines it expects a refusal whenever the scalar lies outside [1, n − 1], which the files reduce modulo n.
