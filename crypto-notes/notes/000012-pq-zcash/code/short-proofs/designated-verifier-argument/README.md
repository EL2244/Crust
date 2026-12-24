# A designated-verifier argument of knowledge from one ciphertext

This folder holds the programs for Section 11 of [the page with this title](../../../notes/short-proofs/designated-verifier-argument.md).

- `eval.c` implements the encryption: keys, the encrypted point, its expansion into selectors, the scan, the fold, the shrink and decryption. It checks the result against the same value computed in the clear and prints the noise after every step. Keys, errors, points and traces come from a test generator with a fixed seed. The byte counts omit the uniform halves, since seeds replace them. `eval_full.out` records a full-size run. `eval.out` contains smaller runs, including a trace that repeats one heavy entry and another with a flipped bit. The arithmetic is in `ring.h` and `gf148.h`.
- `session.py` exercises the inner protocol, the walks and the table on a small random circuit, in runs with honest servers, false gates, altered messages and the attack of Proposition 13. It names the check that refuses each false run. The value $f(z)$ stands in for the decryption, and a random string for the root of the nonce tree.
- `kernels.c` holds the scan shared by a cohort, a pass over the trace in the clear and the zero check, each accompanied by a test.
- `product_gates.py` carries out multiplication in GF(2^192) with 1,269 AND gates.
- `block_sizes.py` prints the core-SVP block sizes of the ten secrets, and again with more samples, using `../../shared/lattice_size.py`.
- `figures.py` derives the gate counts, bytes, times and bounds from these outputs together with `../blake3-leaf-proof/counts.out`, `../blake3-leaf-proof/bounds.out` and `../../shared/tachyon-sizes/tachyon_sizes.out`.

`sh run.sh` compiles the C programs and produces all `.out` files except two. `sh run.sh full` generates `eval_full.out`, whose error statistics move in the last digit from run to run, since the threads add floating-point values in varying order. `sh run.sh times` generates `times.out`, and builds the program `leaf` in `../../shared/blake3-proof`. For the C programs, GCC, AVX-512 and carry-less multiplication must be available.
