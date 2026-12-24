# Bounds for a ledger under a one-layer seal

These scripts go with [the page on the one-layer seal](../../../notes/systems/seal-oracle-steps.md). They need only Python 3, and each `.out` file is the output of the script of that name.

    python3 budgets.py
    python3 bits.py

`budgets.py` counts the classical work that the bounds charge to the attacker: honest work, and the time to extract from seals, wallet proofs and the tower, at three loads. It also counts the gates per query in Lemma Q.

`bits.py` evaluates the extraction error Er of Lemma H, and the table in section 5. Each figure is the base-2 logarithm of the work, in compressions, at which a bound reaches its target, rounded down to a tenth. A row of the table adds one extraction error for each use of the random-oracle heuristic, and one term for collisions and preimages. The script also prints the bound in the seal's row when the attacker adds no work, or one quantum query.

The tower's row has no term for folding. Its classical figures, and its quantum figure at the constant 6, agree with those for 2^40 cells in B.5 of [the sealed-cell design](../../../notes/systems/sealed-cell-design.md).
