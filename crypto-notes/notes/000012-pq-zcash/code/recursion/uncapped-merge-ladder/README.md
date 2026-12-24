# Code for merging with no declared size or depth

`ladder_bits.py` evaluates Theorem L and Corollary 1 of [Merging with no declared size or depth](../../../notes/recursion/uncapped-merge-ladder.md), for classical attackers and ideal oracles. It prints the ladder's and the plain form's rows of the table in Section 10, the extractor's time at those rows, the bits of Part III and the example in Section 9. Its output is in `ladder_bits.out`.

`layouts.py` counts the hash calls and log bytes of the merge proofs with 32-byte evaluations, and the on-chain bytes of a payment in Part III. Its output is in `layouts.out`. The prototype in [`oracle-free-merging`](../oracle-free-merging), built with `-DUNSIZED`, makes and times these proofs.

Both need Python with numpy and run in a few seconds. The layouts, round errors, grinding and work factors come from [`shared/merge-bound`](../../shared/merge-bound). `ladder_bits.py` searches over the number of rungs and the product of their shares, and sets the extractor's other parameters by formula.
