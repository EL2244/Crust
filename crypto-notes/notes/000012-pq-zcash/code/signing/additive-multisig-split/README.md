# Splitting and merging Module-LWE sums

Code for [Additive multi-signatures that absorb overlaps can be split](../../../notes/signing/additive-multisig-split.md) and [its supplement](../../../notes/signing/additive-multisig-split-bounds.md).

`split_merge.py` runs Section 4 at ring degree 8 with tags of four digits, a toy size that shows the algebra and is far too small to hide a secret. It implements commitments, Split, the verifier and the merge, with the rule that drops classes whose tags collide.

- With distinct tags, it makes 40 commitments in 39 classes, merges random sets of them 60 times, splits the full sum, counts the matrix–vector products of Theorem 6, and restricts the sum to a subset. A wrong sum and a rogue commitment are rejected.
- It then finds four pairs of valid commitments with colliding tags, by trying errors, and merges 120 times. Every output is accepted and equals the sum over the kept classes. As a control, a merge that keeps the colliding classes is rejected.
- Two further runs show what a collision allows: commitments without atoms pass together, and a commitment with an honest signer's tag removes that signer's atom from the sum.

Run `python3 split_merge.py`, which needs numpy. The output is in `split_merge.out`.

`sizes.py` computes the sizes, block sizes and operation counts of Section 5, the figures after Theorems 2 and 4, and the example after Lemma 10. It uses [`lattice_size.py`](../../shared/lattice_size.py). Run `python3 sizes.py`. The output is in `sizes.out`.
