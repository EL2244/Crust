# The terms of the cell design's privacy bound

`bits.py` evaluates the formulas behind Section 7 of [the privacy theorem for the cell design](../../../notes/zero-knowledge/cell-privacy-theorem.md): the queries at which each term reaches 1, the terms that do not grow with the attacker's later work, and the widths that profile P2 asks for. Each term includes the theorem's factor of two. The Module-LWE rows model an advantage as time over the core-SVP cost, and one row grants each PRF key only 128 bits. For forged spends it takes the bound on spend authority from [the transfer bounds' script](../../systems/cell-transfer-bounds/bits.py). The leading part of the term `circ` is computed with [the quantum bounds for delivery](../../delivery/delivery-kem-quantum/).

Run `python3 bits.py`. Its output is in [`bits.out`](bits.out).
