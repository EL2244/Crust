# What a lattice signature may show: code

These programs go with [What a lattice signature may show, and a split-prover barrier](../../../notes/zero-knowledge/lattice-signature-exposure.md). Each one's output is stored in `NAME.out`. The Python scripts need NumPy and take a few seconds.

- `bounds.py` evaluates the constants of Lemmas 3 to 6 and Theorem 2, in double precision.
- `tilt.py` estimates how far the standard signer's challenge depends on the key, and how often the recount asks for a new signature. It evaluates the formula of Lemma 2(e) on 8 uniform values of $t_0$ and 500 challenges.
- `linking.py` evaluates the failure probabilities and terms of Section E, the abort rate of Section F, and the figures of Sections G and H. It also runs Section I's test for a shared matrix on simulated signatures of the zeroed signer, 50 pairs under one key and 50 under two.
- `windows.c` checks the lattice bound in Lemma 4(b) for every orbit of up to four roots. It reduces bases with LLL in double precision, and then checks their recurrence, determinant and Gram–Schmidt norms in exact integer arithmetic.

The last needs GMP, and takes about a minute:

```sh
cc -O3 -march=native -fno-math-errno -o windows windows.c -lgmp -lm
for s in 1 2 3; do ./windows $s; done
for part in 0 1 2 3; do ./windows 4 $part 4; done
```
