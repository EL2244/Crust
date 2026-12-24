# Code for the flat authority proof

These programs go with [the flat authority proof](../../../notes/signing/flat-authority-proof.md). The prototype's runs are in [`prototype/`](prototype/). The three scripts need only Python 3. Run each with `python3 NAME.py`; its output is in `NAME.out`. They take their formulas from the scripts of the pages that prove them, which `borrow.py` loads.

- `bits.py` counts the hash calls of A from the lengths of its inputs and computes two small figures of the privacy sections. It also evaluates the bounds of Theorem 1 with the heuristic steps granted at no loss, and adds up the proofs of a two-cell payment. The seal's term is Lemma H of [the seal theorems](../../../notes/systems/seal-oracle-steps.md), and the other terms are those of B.11 and B.12 of [the sealed-cell design](../../../notes/systems/sealed-cell-design.md).
- `published_bounds.py` reads the parameter sets in `shapes.txt`. It computes each proof's length and weakest round, tests the conditions on a hiding shape, and counts what published proximity gaps guarantee for the last level.
- `other_signatures.py` sizes a proof with sixteen hypertree signatures, and counts the hash calls of sixteen checks of SLH-DSA-128s.
