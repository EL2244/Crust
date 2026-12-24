# Theorems of this folder

Design or topic: Rime with earned responses.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`maskedSum`](Main.lean#L6) | [`MaskedSum`](Statement.lean#L76) | Lemma A1 of proofs/rime-earned-nearer.md: for any matrix modulo q with a dual sum of at most 2^-30 at a share under 1/2 of a diagonal covariance, 2 ≤ t ≤ g independent exact Gaussian nonces on fixed cosets, an order of at least 2, fixed shifts at any angles with clipped masses of at most 1/2, and tests with one M above 1 that accept at most d_0 under their exact rate and never over it, given that all tests accepted and that only the sum shows, the Rényi moment of the sum of the kept nonces against the sum of ideal ones is at most the exponential of a sum of written costs, one for each shift; matrix, covariance, M and d_0 are shared, and there is no game, mask, flag, sampler or row. | 83 |
| [`masses`](Main.lean#L8) | [`Masses`](Statement.lean#L83) | Under the premises of EarnedNearer.Main.maskedSum the real and the ideal weight of each holder have finite positive sums over its coset. | 51 |
| [`alone`](Main.lean#L10) | [`Alone`](Statement.lean#L89) | For one holder, under the premises of EarnedNearer.Main.maskedSum on matrix, constants, shift and test, and for a test that accepts surely where its exact rate is 1, the Rényi moment of the kept nonce against the Gaussian around minus the shift is at most the exponential of the written cost of a release, at any shape of the matrix; the flag is not priced. | 62 |
| [`rises`](Main.lean#L12) | [`Rises`](Statement.lean#L96) | For constants that meet the premises of EarnedNearer.Main.maskedSum, the clipped mass and the costs of a shift there and in EarnedNearer.Main.alone are not negative and do not fall as the shift grows, while the clipped mass stays at most 1/2. | 37 |

## Witness

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`gains`](Witness/Main.lean#L7) | [`Gains`](Witness/Claims.lean#L15) | Witness: at the constants of one row for 19 of 25 signers (M = 1.1757, order 384, three of nine holders, with a smoothing error of 2^-1500 and two choices for narrowing that are not the row's) and a shift of length 0.03, constants and shift meet the premises of EarnedNearer.Main.maskedSum and the written cost under masks is at most 2^-30, where the written cost of a release alone is at least 2^-28. | 44 |
| [`live`](Witness/Main.lean#L8) | [`Live`](Witness/Claims.lean#L19) | Witness: under each positive diagonal covariance there is a shift of each length, and each shift has a test that meets the premise on tests of EarnedNearer.Main.maskedSum (an exact coin, and no sampler). | 13 |
| [`matrices`](Witness/Main.lean#L9) | [`Matrices`](Witness/MatrixClaims.lean#L17) | Witness: at the shape of ML-DSA-87, all matrices but a share of 2^-300 have a dual sum of at most 2^-1500 at 0.14 times each diagonal covariance with widths from 23,000 on in the first part and from 4,200 on in the second. | 49 |
| [`atRow`](Witness/Main.lean#L10) | [`AtRow`](Witness/RowClaims.lean#L11) | Witness: for a matrix with the dual sums and a covariance with the widths of EarnedNearer.Witness.Main.matrices (the shape of ML-DSA-87), M = 1.1757, three shifts of length at most 0.03 at any angles and tests that accept at most 2^-57 under their exact rate and never over it, the Rényi moment of order 384 in EarnedNearer.Main.maskedSum is at most exp(3 · 2^-30); this M is that of a row for 19 of 25 signers, and the claim does not reach the levels of this row that lie above 0.03. | 75 |
| [`atBase`](Witness/Main.lean#L11) | [`AtBase`](Witness/BaseClaims.lean#L10) | Tie: the bound of EarnedNearer.Main.maskedSum holds for the draws and tests of RimeCapped.Main.prices in ML-DSA-65's format (nonces on cosets, each given a set flag, against Gaussians around minus the shifts), at one set of places and one challenge, under the premises of both. | 201 |
| [`needsGood`](Witness/Main.lean#L12) | [`NeedsGood`](Witness/ControlClaims.lean#L17) | Control: on the integers at a width that does not smooth them, the bound of EarnedNearer.Main.maskedSum can fail under all its other premises (one case). | 69 |
| [`needsBand`](Witness/Main.lean#L13) | [`NeedsBand`](Witness/ControlClaims.lean#L21) | Control: for tests that may accept far under their exact rate but accept at some point, the bound of EarnedNearer.Main.maskedSum can fail under all its other premises (one case on the integers). | 82 |
| [`needsSum`](Witness/Main.lean#L14) | [`NeedsSum`](Witness/ControlClaims.lean#L26) | Control: if each nonce shows and not only the sum, the bound of EarnedNearer.Main.maskedSum can fail under all its premises (one case on the integers, at toy constants). | 78 |
