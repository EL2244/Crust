# The cell design in the standard BLAKE3 mode

`figures.py` computes the call counts, hiding distances and bit counts of [the page](../../../notes/systems/cell-standard-blake3-mode.md). Run `python3 figures.py`, which needs only the standard library; the output is in `figures.out`.

The bit counts evaluate Theorems E and S of the page's Section 4. The script reads the proof shapes from the prototype's [`counts.out`](../../shared/cell-prototype/counts.out), and computes from them the constants $m$ and $c$ of Section 5, item 1. It lays out the fold's steps to count the digests that each one names. The honest work per cell, the cost of a scan, the time of an extraction and the caps on keys and runs are those of Section 4 of [the transfer bounds](../../../notes/systems/cell-transfer-bounds.md). The hashes are ideal oracles, one-wayness has its generic value, and the random-oracle heuristic is taken to lose nothing. Two blocks near the end give the figures of Section 5, items 8 and 10, at BLAKE3's 128-bit target.

The prototype is in [`../../shared/cell-prototype`](../../shared/cell-prototype).
