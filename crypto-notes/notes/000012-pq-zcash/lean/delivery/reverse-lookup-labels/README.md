# Reverse lookup and labels

These files go with [the page on reverse lookup and labels](../../../notes/delivery/reverse-lookup-labels.md). Their theorems are in the namespace `ReverseLookup`, and have no probabilities or reductions.

[NoDoubleSpend.lean](NoDoubleSpend.lean) checks Theorem 3(a) and the moves of the pointer in Theorem 3(b), given witnesses and with no collisions. A `Ledger` is a chain of included versions, in the order in which validators processed them. A `Version` has a note key, its anchor's frontier, an expiry, the epoch of its inclusion, and a blob with a tag for each level. The structure carries the rules as hypotheses:

- On a table that is the output of Prep on a set of keys, Rec returns a key of that set on every tag that is well formed for that key. This is property (C).
- A version is included within its window, which has at most $\mu$ epochs, and not before the note's birth.
- Every tag of a blob is well formed for the key of the node that contains the expiry.
- Epochs of inclusion do not decrease along the chain.
- Validators keep the set of epoch $y$ for as long as $y+\mu$ exceeds the current epoch. They reject a version that shows, for an epoch from its frontier to the current one, a nullifier already inserted in that epoch's set.

`Ledger.Pointer` says how far a proof can move its pointer. The pointer starts at the note's birth. A read step takes an epoch at or below the pointer, needs the nullifier to be absent from that epoch's tree, and sets the pointer to the next epoch. A fact step needs, for each epoch from the pointer up to the end of its range, a node over it whose key, for the parameters of that epoch, is in a table that Prep built. The fact must be made at a frontier past that epoch, and on that table Rec must not return the key for any blob included before that frontier and archived in the node under those parameters. The step moves the pointer at most to the end of the range minus a set-back.

- `pointer_sound`: if the pointer reaches `z`, with fact steps set back by $\mu-1$, then no version of the note is included before epoch `z`.
- `no_double_spend`: if every version's pointer reaches its frontier, with the same set-back, then no two versions have the same note key.
- `read_complete`: if no version included before epoch `z` inserted a nullifier of the note, read steps reach `z`.
- `fact_complete`: a single fact step over a range of the tree's epochs that starts at or below the pointer advances the pointer to the end of the range minus the set-back. Its hypotheses are that each node of the cover has a table holding the note's key, that Rec, on the blobs archived in the node, returns only the key a tag was made for (property (N)), and that this key is not the note's.
- `honest_proved`: a ledger with $\mu=2$ and $h=12$ meets the rules and the hypothesis of `no_double_spend`, with a note spent in epoch 2,048 whose pointer the proof moves there by `fact_complete` and one read step. Its tags show their keys.
- `set_back_needed`: in such a ledger a note is spent twice if fact steps are not set back.

[CoverSize.lean](CoverSize.lean) completes Lemma 1 for the cover of [DyadicCover.lean](../../sets/oblivious-sync-reads/DyadicCover.lean): its nodes are maximal (`cover_maximal`), and there are at most $2h$ of them (`cover_length`).

[Release.lean](Release.lean) builds on [TagTreeLabels.lean](../../sets/oblivious-sync-reads/TagTreeLabels.lean). It defines gadget matrices with balanced digits over $\mathbb{Z}_q$ (`gadget_digits`, `col_digits`), and the tree of a list of nullifiers (`mem_tree`). `release` is Theorem 4(a) in the matrix form at $d=2^{14}$, $q=2^{410}$ and $g=2$ (levels with $i+j<2$). Its hypotheses are the noise bounds of Form on the tag encodings $c$, the inclusion of the nullifier, and an encoding $y$ of $s(P_i-G)$ with error at most $\varphi_i$ ($0$ at level 0, $2^{149}\beta$ at level 1). For $i=1$ that encoding is assumed here, not derived from the level-0 step. It also says that a coordinate has one candidate unless the unrounded label is within $2E$ of a multiple of $\Delta$, which is Lemma 6(b) (`one_candidate`), and `margin` checks that $\Delta\ge 2^{16}wE$.
