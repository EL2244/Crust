# Quantum rewinding for Kilian's protocol and interactive BCS: numerical checks

These programs compute the figures of [the page on quantum rewinding](../../../notes/quantum-proofs/quantum-kilian-rewinding.md) and check its proofs on small matrices. They need Python with numpy and scipy. Run each one in this folder; `NAME.out` holds the output of `NAME.py`. The code calls a position a *place*.

| Program | What it does |
| --- | --- |
| `constants.py` | Computes the worked example of Section 1, with its digest widths for a random function, and checks the inequalities between the constants in the proofs |
| `fill.py` | A library: Fill as an exact channel on density matrices |
| `operator_steps.py` | Checks Lemma 1 (the "ridge identity"), Lemma 2, and the realizations and the game's state in Lemma 3. Runs Fill on a state that opens each position rarely ("light places") and reports the largest loss against ζ. Runs it on ten provers for five challenges and compares the expected number of responses with the bound of Corollary 5 |
| `epoch_test.py` | Checks the unmeasured (U) and measured (M) bounds in Step 4 of Lemma 3. Compares the cost of one epoch with its allowance of ζ/(2J), on a grid, by hill climbing, and with many colliding values |
| `end_to_end.py` | Runs the reduction of Theorem 1 on 12 two-round provers, with an adaptive verifier |
| `short_window.py` | Shortens the window of Dephase until the bound for Fill fails |
| `differing_symbols.py [WALKS]` | Checks each operator step and the whole game of Lemma 4, on random one-round circuits ("walks") with two boxes, 16 by default |

The last program calls the weight of differing symbols `a`, and takes ζ to be the larger of a/2 and 0.001. It reports the game's advantage against (a − ζ)/8 only where a > ζ, since otherwise the lemma holds trivially. This leaves 14 of the 16 walks.

The dimensions are small, and the cases for one epoch and for the whole reduction are far from tight.
