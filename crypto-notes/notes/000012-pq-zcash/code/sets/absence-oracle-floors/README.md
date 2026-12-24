# Lower bounds for openings and absence: numbers and small checks

These scripts go with [the random-oracle lower bounds for openings and for absence over many epochs](../../../notes/sets/absence-oracle-floors.md). Run each with `python3`. The `.out` file of the same name holds its output.

- `floors.py` evaluates Theorems 1 to 4 and 6 against classical attackers, with the parameters of Section 7 of the page, beside the cost of Merkle trees. It searches a finite grid of each theorem's free parameters, so the best bounds may be a little higher.
- `profile.py` tests the inequality that ends the proof of Theorem 4, on random convex functions.
- `worlds.py` builds 300 random schemes small enough to enumerate every oracle. On each it computes the entropies exactly, and checks Lemmas 1(d), 4(a) and 4(b) and the divergence identity in the proof of Theorem 3. It does not test the forgery of Lemmas 2 and 3.
