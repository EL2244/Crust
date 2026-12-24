# Round errors at the 27 sizes

`bits.py` computes the round errors quoted on [the page on the proximity bound](../../../notes/systems/trusting-proximity-bound.md). For each of the 27 sizes it gives the error of the round of seeds and of the round of query points, before and after grinding, and for the wallet and recursive proofs also the round of $\zeta$. It reads the parameters from the tables in [the page's Lean](../../../lean/systems/trusting-proximity-bound/README.md), and compares the block proof's rows with [the table of formats](../../recursion/masked-wallet-aggregation-layouts/formats.md).

Run `python3 bits.py`, which needs only the standard library. Its output is `bits.out`. Bits are $-\log_2$ of an error, computed exactly and rounded down to a hundredth.

`python3 rounds.py` prints `rounds.out`: the rounds whose error is a constant over the size of the field, the largest number of unknowns in the extractor's system, and the block proof's levels whose domain size divides $2^{64}$. It reads `bits.out` and the table of formats.
