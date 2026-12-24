# Lean for keyless message detection

[KeyEncoding.lean](KeyEncoding.lean) proves the lower bound and the algebraic steps of the construction in [the page on message detection by servers that hold no keys](../../../notes/delivery/keyless-message-detection.md). The security games, reductions, norm bounds, circuit depths and parameter constraints are argued on that page. All names are in the namespace `KeylessDetection`.

| On the page | In Lean | What is checked |
|-|-|-|
| Lemma 1, the key equation | `ke_step`, `ke_mul`, `ke_path` | Three of the identities, over any commutative ring: the expansion of $-W_ih$ in one step down the tree, the product of two encoded bits, and, given the steps, their composition along any path, with $T_{\alpha}$ written out as `pathSum`. |
| Lemma 2, the swap | `swap`, `embed` | The exact cancellation, given the key equation and with every noise term explicit; and the rounding error when rounded multiples of $Q/q$ are summed against a binary column. |
| Lemma 5, offsets | `offsets_rd` | The lemma for one coordinate: for $M$ values and $q_0/8>2EM$, there is an offset below $q_0/8$ after which no error of size at most $E$ changes $\mathrm{rd}$. |
| Lemma 6, the walk | `presence` | The induction: the walk finds the reader's first entry, and a node is present exactly when it holds one. |
| Theorem 10 and Corollary 11(a) | `download_bound`, `hidden_count` | The lower bound, for uniform randomness on a finite set: any family of assignments of at most $\tau$ slots, any transcript and decoder, error $\eta$ and privacy $\varepsilon$; and its case for all assignments. |

`presence` takes the leaf test as a predicate `own`, and the behavior of labels as a hypothesis, `Ok`: at each node, the label is present exactly when the walk from that node finds an entry. On the page, this comes from the cancellation of pads and from the stop pad. True labels meet the hypothesis (`true_labels`), and one planted label hides an entry (`planted_hides`).

A scan that sends one bit per slot meets the hypotheses of `download_bound` with $\eta=\varepsilon=0$ (`scan_meets`). If it sends nothing to an unpaid wallet, it still decodes every assignment, and one payment shows with certainty (`short_leaks`).
