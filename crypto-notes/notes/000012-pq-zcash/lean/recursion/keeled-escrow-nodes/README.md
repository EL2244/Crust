# Merging at any depth with encrypted witnesses and keels: Lean proofs

These files prove three steps of [the page of this name](../../../notes/recursion/keeled-escrow-nodes.md), in the namespace `HashProofs.KeeledNodes`.

- `share_check`, in [ShareCheck.lean](KeeledNodes/ShareCheck.lean), is the step of Lemma 1 that adds check (C5). It starts from the conclusion of Theorem B1 in [the base page's folder](../registered-escrow-leaves/), and takes any weights on the rows, over any extension of the field of symbols.
- `further_share`, `further_share_many` and `further_share_short`, in [FurtherShare.lean](KeeledNodes/FurtherShare.lean), are Lemma 4, as counts. The oracle's values at the polynomial's points and the set of challenged points are uniform, and the points already in the query log are a fixed set. The first theorem gives the exact number of pairs for which that set lies inside the challenge and the other challenged tags match the table. `default_tags` shows that at the default parameters this is a fraction below $2^{-100}$ of all pairs.
- `self_bound`, in the same file, is Step 7 in the proof of Theorem 1, which removes $`p_{\Phi}`$ from the right side of its own bound.
