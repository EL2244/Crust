# Numerical checks of the oracle lemmas

`links.py` goes with [the lemmas for parallel quantum queries](../../../notes/quantum-proofs/quantum-oracle-kit.md). It builds one block of a round, finds by power iteration the norms that (W), (F), (F\*) and (C) bound, prints each as a fraction of its bound, and fails if one exceeds it. The columns marked K9 use the operators and the smaller constants of that section.

The terms are those of Section K4 of the page, and $p$ is the probability that a cell has a given digest. In the first part, slots may or may not share cells and digests, and each digest has two full values. This part tries both fixed and random sets of patterns. The second part uses walks in which the next value depends on the cell found. In both parts, the values that no slot names are merged into two basis states, by the sign that the query gives them, and this makes small $p$ possible. The third part keeps whole cells of 64 or 256 values.

Run it with `python3 links.py`, which needs NumPy and takes under a minute. Its output is in `links.out`.

`figures.py` evaluates the bounds of K1, K3a, K3b, K5, K6 and S4 at the page's default counts. Run it with `python3 figures.py`. Its output is in `figures.out`.
