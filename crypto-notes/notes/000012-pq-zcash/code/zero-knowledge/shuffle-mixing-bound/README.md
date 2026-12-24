# A mixing bound for separately checked shuffles

These scripts give the figures in [the mixing bound for shuffles](../../../notes/zero-knowledge/shuffle-mixing-bound.md). Run each from this folder with `python3 NAME.py`; `NAME.out` is its output.

- `bounds.py` computes how long a list must be for a given number of stages, the constants of Proposition 5, and how close the bets of Section 3 come to the bound.
- `degrees.py` lists the least degrees of the nontrivial irreducible representations of $S_n$ and $A_n$ up to $n=40$, as a test of Lemma 3.
- `search.py` looks for strong tests on $A_5$, $A_6$ and $A_7$, improving one test at a time from random starts, and compares the best with Theorem 1. The search is local, so its figures are lower bounds on what tests can reach. It needs NumPy and takes about two minutes.
