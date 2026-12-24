# Figures for the lower bounds on mergeable digests and addable commitments

These scripts compute the figures in Section F of [the lower bounds for mergeable digests and addable commitments](../../../notes/sets/mergeable-digest-barriers.md). The bounds concern schemes built from a random oracle alone. A length is *ruled out* at $\lambda$ bits if an attacker with $T$ classical queries and unlimited computation has advantage above $T/2^{\lambda}$.

- `bounds.py` (needs numpy and scipy) evaluates Theorems 1 to 6. For Theorems 4 to 6 it searches a grid of parameters, so each threshold is what our proofs give on that grid. It also tests the one-coordinate inequality of Lemma 2 on random functions, finds the largest θ at which functions with two values satisfy it (`two-valued ceiling`), and runs a toy version of the two-message opening of Proposition 7.
- `exact.py` (needs mpmath) repeats the figures for Theorems 4 to 6 in 60-digit arithmetic at the parameters found, some of which it reads from `bounds.out`. It also computes the birthday search for sums of few terms, and the balance bound of Proposition 7.
- `variants.py` (needs all three) computes the figures for variants of the games: hiding for many commitments at once, terms of three kinds in Theorem 1(c), and a false total in one direction in Theorem 6. It also gives the sizes and BLAKE3 calls of Proposition 7.

Run a script from this folder with `python3`. The `.out` file of the same name holds its output.
