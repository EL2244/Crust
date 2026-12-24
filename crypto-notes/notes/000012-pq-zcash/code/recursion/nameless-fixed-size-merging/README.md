# Weights for merging without names

`rules.py` evaluates the formulas of [fixed-size merging without names](../../../notes/recursion/nameless-fixed-size-merging.md). For the coin rule and the two size rules it prints the losses of Theorem A, the bits that they leave, and the number of levels that each kind of move uses. The column "slack" is the least margin, in bits, in the conditions on the errors of the random walk. For each row of Section 5 it then prints the moduli, the noise budget and the sizes of digest, fingerprint and keys, which [`params.py`](../capped-fixed-size-merging/) finds and checks.

Run it with `python3 rules.py`, which takes a minute and a half. It needs only the standard library, and `rules.out` is its output.
