# Bounds for the signing device

These scripts go with [Spend authority from a stateless hash-based signer, against quantum queries](../../../notes/signing/device-authority-quantum.md).

`bounds.py` evaluates the formulas of Sections 1 to 3: the ladder probabilities, the cover bound of Lemma 2, Theorem 1 and the collision term. It does so for the three parameter sets in the page's opening table. It needs numpy and takes about ten seconds, and `bounds.out` is its output.

    python3 bounds.py

`tables.py` uses the same formulas for Sections 4 to 6: Theorem 3, Lemmas S and T, and the tables of Section 6, which vary the honest parties' work (loads A to E), the numbers of keys and signatures, and the widths of labels and digests. It takes about half a minute, and `tables.out` is its output, where WS-128 is the walk signature's main set.

    python3 tables.py
