# The compact form

A signature reveals roughly 100 nodes of the tree, and the last challenge, which is not known during presigning, decides which ones. Presigning therefore shares, by default, all `2L - 2` nodes below the root; we refer to this encoding as the *table*. The compact form (`NodeCode::Sketch`, `tfaest presign --nodes sketch`) shares a linear sketch of these nodes, not the nodes themselves. For the fast parameter sets the sketch has 272 elements where the table has 4606, and for the small ones it has 262 where the table has 45,054. As a result, the signers' inputs, the last opening and the stored presignature all get shorter, and for EM-128f and 2-of-3 the stored presignature goes from 150 kB to 12 kB. Signing needs roughly 0.5 ms of extra CPU time (2.7 ms for EM-128s). Nothing changes in the signatures, the online traffic, the rounds or the assumptions.

Notation follows [threshold.md](threshold.md#notation). Nodes that are hidden leaves or ancestors of a hidden leaf are *hidden*, and the value of node `a` is `k_a`.

Consider first a single hidden leaf. No level of the tree then has more than one hidden node, and any other node is revealed or can be computed from nodes revealed further up. Sharing two sums per level is enough: one over all left children, one over all right children. The child that is to be revealed equals the sum on its side minus the children of the non-hidden nodes, and the latter are known. When there are `tau` hidden leaves, as many as `tau` nodes of a level can be hidden. For this case the sums carry weights that are powers of distinct points. A signer combines them in such a way that the terms of all hidden nodes but one cancel.

## Definition

The children of inner node `a` are `2a + 1 + b` for `b = 0, 1`. *Layer* `h` consists of the inner nodes from `ceil(L / 2^(h+1)) - 1` up to but excluding `ceil(L / 2^h) - 1`. No node of a layer descends from another, so a challenge hides at most `m = min(size, tau)` of them. If the nodes of a layer are numbered from 0, the `i`-th one, `a`, has the point `x_a = X^i`, where `X` is the variable of the polynomial basis of `K`; a test confirms that these are distinct.

**Sketch.** There is one entry for each layer from the root down, each `j < m` and each `b`, in that order:

    Sk(k)[layer, j, b] = sum over a in the layer of x_a^j k_(2a+1+b)

**Release.** Let `c = 2p + 1 + b` be a node that the challenge `I` reveals, so that `p` is hidden. Let `N_p = sum_j n_j Z^j` be the product of `Z + x_q` over the other hidden nodes `q` in the layer of `p`. Then

    R_I(s)[c] = sum_j n_j s[layer, j, b]

Presigning shares `Sk(k)` in place of the nodes. In round 2 a signer sends `R_I` applied to its pad, in decreasing order of `c`. Both maps are `K`-linear, so the coordinator interpolates `R_I(Sk(k))` from any `t` answers.

Whether the table or the sketch is in use is hashed into the `sid` and kept alongside each signer's secret. Under no circumstances may a signer take this choice from the coordinator, since the release map of one encoding, applied to pads that were used for the other, exposes hidden nodes.

## Correctness and privacy

Since `N_p` has degree below `m`, exchanging the sums gives

    R_I(Sk(k))[c] = N_p(x_p) k_c + sum over the layer's non-hidden a of N_p(x_a) k_(2a+1+b)

**Recovery.** `N_p(x_p)` is not zero, and the PRG gives the other terms from nodes revealed in earlier layers. The coordinator thus recovers the revealed nodes layer by layer.

**Privacy.** As with the table, honest signers release under at most one challenge `I`. The right-hand side above contains no hidden node, so `R_I(Sk(k))` depends only on the signature. Fix any `t - 1` parties that include the corrupt ones, and their pads. The other `|S| - t + 1` pads are uniform and correspond one to one to the masked shares, so the masked shares are uniform. A share is a pad plus its masked share, and any further share depends linearly on `Sk(k)` and the fixed parties' shares. `R_I` of every pad can therefore be obtained from `R_I(Sk(k))`, the fixed pads and the masked shares. A simulator needs the same information as for the table, and the error bound is unchanged.

A proof appears in the section "Optimisations" of the paper, in which the compact form is option O3.

## Related constructions

If only one leaf is hidden, the method specialises to the level-sum technique of distributed punctured PRFs (Doerner and shelat, CCS 2017; Boyle et al., CCS 2019). SLAMP-FSS (ePrint 2024/1394) handles several points with linear systems, but its points are fixed at the outset. Here the challenge picks the points afterwards.
