# An encrypted witness in the log

These programs go with [An encrypted witness in the log shortens commitments](../../../notes/systems/closing-merged-logs-bytes.md). Run each with Python from this folder. `NAME.out` holds the output of `NAME.py`. In file names and output, "escrow" means the encrypted witness.

- `escrow_bits.py` evaluates Theorem S1, with the block proof's error added, for the last two rows of the table in Section 4. It also adds the bound on theft at those depths, and counts the added bytes and queries. It needs numpy and imports [`shared/merge-bound`](../../shared/merge-bound).
- `escrow_toy.py` runs the key reader over GF(65521), against provers that can open their commitment to as many as 16 slopes for each line. It counts accepted runs whose key was not read. In those marked "caught", an independent run shows a different opening, which is a collision. In those marked "listed" the openings agree, and the proof of Theorem S1 bounds their rate by $2^{-b_0\tau}$. No prover exceeds that bound beyond sampling noise.

The other rows of the table come from [`supply_theft_bits.py`](../closing-merged-logs/supply_theft_bits.py), on its lines "supply, words 64", "words 32" and "Delta 2^26".
