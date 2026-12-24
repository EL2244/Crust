# Widths and toy checks for table filling

These programs go with [Extracting from Merkle trees without repairing the prover's state](../../../notes/quantum-proofs/table-filling-extraction.md). They need Python with numpy, and `energy_checks.py` also needs scipy. Run each with `python3 NAME.py`; its stored output is `NAME.out`.

| Program | What it does |
|-|-|
| `bound.py` | A library: Theorem 2 as a function of its parameters, a grid search over them, and the least node and digest widths that the theorem allows. It refuses a case that charges an honest proof fewer steps than its hash calls. It also has the widths for Theorem 1, for the retry loop and for a tree hash that is a random oracle |
| `widths.py` | Prints the tables and figures of the opening and of Section F, in about two minutes on two cores |
| `assumptions.py` | Prints the widths when one assumption of the opening table changes: more time than queries, more openings, a check or a guess over all proofs, a database built from addressable memory. It also prints the counts of gates, calls and bytes that go with them |
| `clock_checks.py` | Checks Lemma 2 on grids, Lemma 3 on random unitaries, the rotations of the clock test, Lemma 4 on random three-step provers, and the arithmetic in the proof of Theorem 1 |
| `energy_checks.py` | Runs the test for H of Section D gate by gate on random two-round provers, and checks Lemma 5 on them, in about a minute |

In `widths.out`, `cubic` is the bound of Lemma 6, with the two stages of a collapsing game priced apart, and `root` the square-root value of Section F. `node` and `digest` are widths in bits, and logarithms are to base 2. A triple is for strings of length 2¹⁴, 2¹⁶ and 2¹⁸. The search is on a grid, so the widths are upper bounds for what Theorem 2 allows.

Ratios in `clock_checks.out` and `energy_checks.out` divide the left side of an inequality by its bound, so none should exceed 1.
