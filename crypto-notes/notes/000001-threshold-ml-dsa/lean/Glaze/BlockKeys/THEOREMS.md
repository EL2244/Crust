# Theorems of this folder

Design or topic: Glaze.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`bound`](Main.lean#L5) | [`Bound`](Statement.lean#L48) | In the linear Gaussian model over the reals with exact sums, for sets of exactly T among N parties in two blocks and a sharing whose parts read only the signers of their own block, the largest variance of one part is at least F_2, the least value of a written matrix program for this cut, times the least variance that the key keeps against T - 1 parties; F_2 does not bound the mean over a set, and at 17 of 25 Lean gives only F_2 ≥ 2.2103 (the least factor of all linear sharings with exact sums, rounded down), where proofs/glaze-block-keys.md computes 4.45 on blocks of 12 and 13. | 35 |
| [`besidePublic`](Main.lean#L6) | [`Public`](Statement.lean#L51) | The bound of Glaze.BlockKeys.bound also holds if parts, sums and the two-block condition hold up to one space that each coalition sees, for the variance that the key keeps against views that include this space. | 21 |
| [`attained`](Main.lean#L7) | [`Attained`](Statement.lean#L56) | In the model of Glaze.BlockKeys.bound, at each T of N and each cut some matrix gives the least value F_2 and some sharing on two blocks meets the bound, for a dealer that draws correlated real vectors at no cost in a space with one dimension for each coalition of T - 1, and coalitions that see no public key and no response; vectors are not counted. | 35 |
| [`approached`](Main.lean#L8) | [`Approached`](Statement.lean#L63) | In the model of Glaze.BlockKeys.bound, at each T of N and each cut and for 0 < ε < 1, some sharing on replicated pieces with correlated real values comes within the factor 1/(1 - ε) of F_2, for a dealer that draws them at no cost and coalitions that see no public key and no response; no claim draws them from seeds or bounds the variance of a piece. | 39 |
| [`threeOfFive`](Main.lean#L9) | [`ThreeOfFive`](Statement.lean#L66) | At 3 of 5 on blocks of 2 and 3, the value F_2 of Glaze.BlockKeys.bound lies between 1.769 and 1.771. | 18 |
| [`met`](Witness/Controls.lean#L40) |  | Witness: at each T of N and each cut, some sharing on two blocks keeps a deviation of 1 with parts of variance at most F_2, so it meets Glaze.BlockKeys.bound with equality. | 32 |
| [`one_le_least`](Witness/Controls.lean#L10) |  | Witness: for 1 ≤ T ≤ N and each cut, the value F_2 of Glaze.BlockKeys.bound is at least 1. | 16 |
| [`const_cut`](Witness/Controls.lean#L126) | [`TwoBlock`](Statement.lean#L29) | Witness: with an empty block each sharing meets the two-block condition of Glaze.BlockKeys.bound. | 16 |
| [`pieces_tied`](Witness/Controls.lean#L132) |  | Witness: at 2 of 3 on blocks of 2 and 1, in each sharing on pieces of the form in Glaze.BlockKeys.approached the two pieces for the set with sizes (2, 0) and the two for the sets with sizes (1, 1) have one sum, a linear relation. | 18 |
| [`notTwoBlock`](Witness/Controls.lean#L215) |  | Control: at 3 of 5 some sharing has all parts of variance at most 37/27, below its hidden variance times F_2 for blocks of 2 and 3, so Glaze.BlockKeys.bound fails without the two-block condition. | 30 |
| [`at_17_of_25`](Witness/Controls.lean#L70) |  | Witness: at 17 of 25 and each cut, the value F_2 of Glaze.BlockKeys.bound is at least 2.2103, the least factor of all linear sharings with exact sums (LowerBounds.Looks.factors), rounded down. | 16 |
| [`public_met`](Witness/Controls.lean#L75) |  | Witness: at each T of N and each cut, the premises of Glaze.BlockKeys.besidePublic are met by parts of variance at most F_2 whose sums all miss the key, with the key at distance at least 1 from each view. | 16 |
| [`unseen`](Witness/Controls.lean#L114) |  | Control: at each T of N and each cut, Glaze.BlockKeys.besidePublic fails once the views leave out the public space, on parts that are all zero. | 16 |
