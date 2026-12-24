# Oblivious sync with logarithmic reads, in theory

These scripts run the algebra of [the page](../../../notes/sets/oblivious-sync-reads.md) at toy sizes, which give no security. Run each with `python3` from this folder. Its output is in the `.out` file of the same name. The algebra scripts need numpy.

- `key_equation.py` checks the key equation (Lemma 3) on NAND formulas, and the size of the opening.
- `ladder.py` does the same with an independent secret on each rung (Lemma 6).
- `switch.py` runs the committed switch (Theorem 1) from a large prime modulus down to $q=2^{64}$. It also recovers the secret of our seal when one index is sealed for two program commitments with the same randomness.
- `tree_model.py` is a library: the tree of Section 4 on 16 places, with an ideal switch.
- `tree_wallet.py` tests the invariant of Theorem 2(a), and runs attacks on our scheme, such as those of Theorem 2(d), without and with the wallet's rules.
- `covers.py` computes the cover of every epoch, for one pair of trees (Lemma 5) and for four schedules of eras (Proposition 1), with tables on time, lagging or missing. It also counts the double spends that open when the second lane, the root of the last era or the window is left out.
- `rule_checks.py` uses small linear models to show what goes wrong with a shared mask, an uncertified label matrix, too small a rounding margin, or an index of the switch that is used twice.

The toys have no separate window tags. Their certificates are ideal: the wallet compares a served digest with the true one. So the rules that rest on certificates hold by construction.

`sizes.py` is separate from the toys. It computes the table of sizes in Section 8, and needs only Python.
