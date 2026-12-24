# Theorems of this folder

Design or topic: Moment-matched rejection.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`maskedSum`](Main.lean#L9) | [`MaskedSum`](Statement.lean#L209) | For a good matrix, shifts shorter than B, D₀ ≤ 0.4 and 𝖫 + 𝖫_D/2 ≤ 1, the masked sum of h ≥ 2 accepted responses is within Rényi power 1 + Ξ(h) of a Gaussian on its coset that a simulator knows, for any angles between shares; Ξ(h) may be infinite and no claim bounds the smoothing error ε of a real matrix, so only numbers computed outside Lean make the bound small. | 153 |
| [`oneFlag`](Main.lean#L11) | [`OneFlag`](Statement.lean#L229) | For a good matrix, a shift shorter than B and D₀ ≤ 0.4, the accept flag of one signer is within Rényi power 1 + f_F of a coin of fixed bias, where f_F shrinks with D₀ and the smoothing error ε. | 74 |
| [`masks`](Main.lean#L13) | [`Masks`](Statement.lean#L256) | If each nontrivial character of the pair's distribution is at most ε_m, pairwise masks are uniform on the vectors that add up to zero up to (m ε_m)^(h-1), which says something only when m ε_m < 1. | 24 |
| [`floor`](Main.lean#L15) | [`Floor`](Statement.lean#L268) | A rule that cancels its Hermite coefficients of orders 1 to 2j - 2 exactly still needs a repetition rate of at least E q(Z)² / E q(Z + B)², for a shift B, a standard normal Z and each nonzero polynomial q of degree below j. | 24 |
| [`floorSlope`](Main.lean#L17) | [`FloorSlope`](Statement.lean#L278) | For shifts B ≤ 1, a rule that cancels its Hermite coefficients of orders 1 to 2j - 2 exactly has a repetition rate whose logarithm is at least the largest root of the j-th Hermite polynomial times B, less K B² for a K that is not given, so it gives no figure at a fixed B. | 26 |
| [`shareLength`](Main.lean#L19) | [`ShareLength`](Statement.lean#L284) | The κ additive shares of a key have total squared length at least (r²/κ)(1 + √((κ - 1)f/(κ - f)))², where r is the mean distance from the key to the real span of f shares and 1 ≤ f < κ. | 8 |
| [`nearFloor`](Near/Main.lean#L5) | [`NearFloor`](Near/Statement.lean#L17) | For every rule and shift B and each polynomial q of degree below j, the repetition rate times E q(Z + B)² is at least (1 - (3^j/2) ε_j) E q(Z)², where ε_j is the length of the rule's Hermite coefficients of orders 1 to 2j - 2. | 25 |
| [`nearSlope`](Near/Main.lean#L7) | [`NearSlope`](Near/Statement.lean#L25) | For every rule and shift B and each root x of the j-th Hermite polynomial, the repetition rate is at least (1 - (3^j/2) ε_j) e^(xB - K B²) with K = (e^(xB + B²/2) (1 + B²)^j - 1)/6, where ε_j is the length of the rule's Hermite coefficients of orders 1 to 2j - 2. | 26 |
| [`toyPremises`](Witness/Holds.lean#L5) | [`ToyPremises`](Witness/Toy.lean#L28) | A toy with a zero key and the rule that always accepts meets the premises of the bound on the masked sum. | 107 |
| [`shareLengthTight`](Witness/Holds.lean#L9) | [`ShareLengthTight`](Witness/Toy.lean#L38) | Two orthogonal unit shares attain the bound on the length of shares. | 8 |
| [`slopes`](Witness/Near.lean#L54) |  | At the shifts of the pages: a rule with ε_6 at most 2^-30 has a repetition rate of at least (1 - 2^-21) e^(3.31 B) for shifts B up to 1/10 and (1 - 2^-21) e^(3.323 B) up to 1/40, and one with ε_10 at most 2^-60 has at least (1 - 2^-45) e^(4.858 B) up to 1/40; AllLive.Witness.floor_met meets the first premise, and a table that meets the other two is computed outside Lean. | 20 |
