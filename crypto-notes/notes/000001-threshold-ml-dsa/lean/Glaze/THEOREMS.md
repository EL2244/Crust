# Theorems of this folder

Design or topic: Glaze.

The folders below have an index each.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`combLaw'`](Main.lean#L20) | [`CombLaw`](Statement/Comb.lean#L51) | For any table of N > 0 reals and any nonzero D, the measure with mass 2^-(K+1)/N at K ln 2 plus each entry, for every integer K (not a probability), convolved with the normal law of mean -D^2/2 and variance D^2 has as its density the weighted sum of that law's density shifted to each atom. | 12 |
| [`comb'`](Main.lean#L21) | [`Comb`](Statement/Comb.lean#L55) | For any table of N > 0 reals eps_J and any nonzero D, the sum over all integers K and all J of 2^-(K+1)/N times the normal density of mean -D^2/2 and variance D^2 at x - K ln 2 - eps_J is C e^-x (1 + e(x)), with C = mean(e^eps_J)/(2 ln 2) and &#124;e(x)&#124; at most 2 times the sum over k >= 1 of &#124;c_k&#124; e^(-phi_k^2 D^2/2), where phi_k = 2 pi k/ln 2 and c_k = sum_J e^(eps_J (1 - i phi_k)) / sum_J e^eps_J. | 16 |
| [`latentLaw'`](Main.lean#L22) | [`LatentLaw`](Statement/Latent.lean#L92) | With Sigma positive definite, kappa invertible, &#124;kappa c&#124; <= B for a fixed challenge c, a standard normal latent g and independent centred normal noise n of covariance Sigma - X kappa^-1 (X kappa^-1)^T, the nonce X kappa^-1 g_0 + n is N(0, Sigma), the score -<k, g> - B^2/2 for k = kappa c padded to length B is N(-B^2/2, B^2), and this score less the true log-ratio is independent of the nonce and N(-D^2/2, D^2), where D^2 = B^2 - (X c)^T Sigma^-1 (X c) may be 0. | 51 |
| [`ditherLink'`](Main.lean#L23) | [`DitherLink`](Statement/Latent.lean#L105) | With Sigma positive definite, kappa invertible, &#124;kappa c&#124; <= B, a standard normal latent, independent centred normal noise that fills the nonce's covariance up to Sigma, and the bound (X c)^T Sigma^-1 (X c) <= B^2 - D0^2 with D0 > 0 as a premise, the padded score less the true log-ratio is N(-D^2/2, D^2) for some D >= D0. | 49 |
| [`polar'`](Main.lean#L24) | [`Polar`](Statement/Latent.lean#L127) | A uniform unit vector in R^n times an independent chi radius with n degrees of freedom is standard normal. | 15 |
| [`sphereInvariant'`](Main.lean#L25) | [`SphereInvariant`](Statement/Latent.lean#L131) | The uniform law on the unit sphere is unchanged by every rotation and reflection. | 8 |
| [`latentForced'`](Main.lean#L26) | [`LatentForced`](Statement/Latent.lean#L135) | A uniform direction in R^n, turned by a coin's rotation of any law and scaled by an uncut chi radius with n degrees of freedom, all three independent, is standard normal and independent of the coin. | 18 |
| [`forcedDirection'`](Main.lean#L27) | [`ForcedDirection`](Statement/Forced.lean#L52) | An exact Haar-random orthogonal map (rotations and reflections) carries every fixed unit vector to a uniform unit vector. | 14 |
| [`forcedScore'`](Main.lean#L28) | [`ForcedScore`](Statement/Forced.lean#L59) | For a unit direction a, a key vector k of length B (so the challenge too) and an index e, all fixed before the coin, an exact Haar-random orthogonal map O and an independent uniform shift s give -<k, O a> the law of B times the first coordinate of a uniform unit vector, and make e + s uniform and independent of it. | 23 |
| [`relation'`](Main.lean#L29) | [`Relation`](Statement/Forced.lean#L67) | If &#124;s + B^2/2 - beta rho xi&#124; <= eps with beta >= 0 and 0 <= lo <= rho <= hi, then s lies between -B^2/2 - eps - beta Y(-xi) and -B^2/2 + eps + beta Y(xi), where Y(xi) = hi max(xi, 0) - lo max(-xi, 0) (arithmetic alone, with no proof system). | 7 |
| [`excessMean'`](Main.lean#L30) | [`ExcessMean`](Statement/Forced.lean#L72) | For ends 0 <= lo_j <= hi_j at a uniform index j and an independent xi that is B >= 0 times the first coordinate of a uniform unit vector, Y = hi_j max(xi, 0) - lo_j max(-xi, 0) has mean at least zero and, almost surely, size at most B times the sum of the hi_j. | 21 |
| [`topRadius'`](Main.lean#L31) | [`TopRadius`](Statement/Forced.lean#L79) | Jensen: for independent bounded Y_i with means at least zero and weights in [0, beta_max], every convex increasing f has E f(sum c_i + beta_i Y_i) at most E f(sum c_i + beta_max Y_i). | 6 |
| [`cheaters'`](Main.lean#L32) | [`Cheaters`](Statement/Forced.lean#L90) | For cheaters whose unit directions, key vectors of length B (so the challenge too), indices and weights in [0, beta_max] are fixed before the coin, with interval ends 0 <= lo <= hi and an independent exact Haar-random orthogonal map and uniform index shift for each, a convex increasing function of the largest total score that radii in the named intervals allow has a mean of at most its mean with every weight at beta_max and independent uniform directions and indices, and likewise for the least total and a convex decreasing function. | 40 |
| [`largerRests'`](Main.lean#L33) | [`LargerRests`](Statement/Larger.lean#L43) | For a signer set of any size from T on and even shares over a field in which 1 to N - T + 1 are not zero, the rests of the signers outside a set U* of T - 1 parties sum to the piece of U* plus a value that reads only the other pieces and the estimates. | 35 |
| [`ring'`](Main.lean#L34) | [`Ring`](Statement/Verifiers.lean#L73) | With n signers in a cyclic order and d < n, each checking the d before it, no coalition of at most d members has a member whose checkers all lie in the coalition. | 9 |
| [`ringExact'`](Main.lean#L35) | [`RingExact`](Statement/Verifiers.lean#L79) | With n signers in a cyclic order, each checking the f - 1 before it, and 1 <= f < n, a coalition of f has a member whose checkers all lie in the coalition exactly when it is f members in a row, and n coalitions are of this kind. | 11 |
| [`masked'`](Main.lean#L36) | [`Masked`](Statement/Verifiers.lean#L142) | With the honest signers of each label fixed at the start, independent uniform masks for each label and honest pair and one answer of a party under a label, every program that chooses parties, labels and values adaptively sees the same distribution as from a simulator that answers uniformly until the last honest answer under a label, which completes the sum. | 63 |
| [`trueTotal'`](Main.lean#L37) | [`TrueTotal`](Statement/Verifiers.lean#L270) | In a ring of n > f signers with at most f cheaters, given as premises that all honest signers pass their checks (own pair, sum of the link, window, the f proofs before them) on lists of exactly one pair for each signer, under one label of pool, content, attempt and list with no collision, true honest pairs, proofs sound on the listed pairs and one true link, all honest lists are equal and the listed scores sum, in the field of scores, to the coin plus the honest scores and allowed scores of the cheaters, unless the toss fits a false sum. | 93 |
| [`oneView'`](Main.lean#L38) | [`OneView`](Statement/Verifiers.lean#L277) | Given as premises true honest pairs, sound proofs, replies in honest names bound to their parties and a true link, one honest signer that passes its checks (own pair, sum of the link, window, all other proofs) on a list of exactly one pair for each signer holds scores that sum, in the field of scores, to the coin plus the honest scores and allowed scores of the cheaters, unless the toss fits a false sum. | 88 |
| [`trueTotalChance'`](Main.lean#L39) | [`TrueTotalChance`](Statement/Verifiers.lean#L284) | With the hashed values of a pool's attempts fixed before a uniform toss in F^4, the chance that the premises hold (at most f < n cheaters, all honest signers pass their checks with f proofs each on lists of exactly one pair for each signer, under one label of pool, content, attempt and list with no collision, true honest pairs, proofs sound on the listed pairs, one true link) and an honest signer's total is false is at most the number of attempts over &#124;F&#124;^4; the chance that a premise fails is not priced. | 100 |
| [`manyPools'`](Main.lean#L40) | [`ManyPools`](Statement/Verifiers.lean#L304) | A program that names the offsets of each pool after all earlier tosses, for at most m attempts in all, meets a fresh uniform toss in F^4 that fits a false sum with chance at most m / &#124;F&#124;^4. | 29 |
| [`cheatersTotal'`](Main.lean#L41) | [`CheatersTotal`](Statement/Verifiers.lean#L311) | If each cheater's score is an integer that meets the relation of the forced radius, their sum is an integer between the least and the largest total that radii in the named intervals allow. | 12 |
| [`provedTotal'`](Main.lean#L42) | [`ProvedTotal`](Statement/Verifiers.lean#L321) | A true total whose allowed scores are integers that meet the relation of the forced radius equals, in the field of scores, the coin plus the honest scores plus an integer between the cheaters' least and largest total. | 63 |
| [`keyCheck'`](Main.lean#L43) | [`KeyCheck`](Statement/KeyCheck.lean#L103) | In real arithmetic, with positive deviations, 0 <= omega^2 < 1 and B >= 0, a rest that passes the spectral key check has, for every admissible challenge c, &#124;kappa c&#124; <= B and (X c)^T Sigma^-1 (X c) <= B^2 - D0^2, and the covariance of its nonce's noise lies above omega^2 Sigma_0. | 84 |
| [`checkedDither'`](Main.lean#L44) | [`CheckedDither`](Statement/KeyCheck.lean#L112) | In real arithmetic, for a rest that passes the key check with D0 > 0 at parameters in range, an admissible challenge, a standard normal latent and independent centred normal noise that fills the nonce's covariance up to Sigma, the padded score less the true log-ratio is N(-D^2/2, D^2) for some D >= D0. | 92 |
| [`release'`](Main.lean#L45) | [`Release`](Statement/Attempt.lean#L59) | For real nonces, uncut latents, the ideal exponential over all integers K (not a probability) and one or more independent honest signers that meet the key check's bounds at D0 > 0, the joint measure of their nonces and the honest total v has the density C e^-v (1 + e) against length on the line and nonces whose responses are N(0, Sigma), with &#124;e&#124; at most the comb's ripple at D0, and the total alone reads no key. | 79 |
| [`ratio'`](Main.lean#L46) | [`Ratio`](Statement/Attempt.lean#L71) | Weights (1 + e)(1 + eta) with &#124;e&#124; <= eps <= 10^-4 and &#124;eta&#124; <= eps/10^4, divided by their mean, have mean one, lie within 2.01 eps of one and have variance at most 1.001 eps^2. | 8 |
| [`oneAttempt'`](Main.lean#L47) | [`OneAttempt`](Statement/Attempt.lean#L78) | For real nonces, uncut latents, the ideal exponential over all integers K, one or more honest signers that meet the key check's bounds at D0 > 0 and a ripple at D0 of at most eps <= 10^-4, the nonces given the honest total have a density with mean one, within 2.01 eps of one and of variance at most 1.001 eps^2, against nonces whose responses are N(0, Sigma). | 79 |
| [`lack'`](Main.lean#L48) | [`Lack`](Statement/Attempt.lean#L113) | For a table in [0, ln 2) and an honest score theta that is N(-s^2/2, s^2) (uncut latents), on the totals in [Lambda - a+, Lambda + W - a-) the ideal exponential exceeds its terms 0 <= K < n by at most the lack, whose mass is at most delta(a+) + delta'(a-), where delta(a) is the mean mass of the ideal exponential on [Lambda - a - theta, 0) and delta'(a) = 2^-n E e^(-lambda (a + theta - Lambda - W + n ln 2)) for any lambda > 0. | 31 |
| [`lackConvex'`](Main.lean#L49) | [`LackConvex`](Statement/Attempt.lean#L123) | For a table in [0, ln 2) and an honest score theta that is N(-s^2/2, s^2), the mean mass delta(a) of the ideal exponential on [Lambda - a - theta, 0) is convex in the cheaters' total a once the ripple at some D0 in (0, s), times 1 + 1/sqrt(s^2 - D0^2), is at most one. | 23 |
| [`meanLack'`](Main.lean#L50) | [`MeanLack`](Statement/Attempt.lean#L132) | For a table in [0, ln 2), a convex delta, lambda > 0, interval ends 0 <= lo <= hi and a fixed number of cheaters whose unit directions, key vectors of length B (so the challenge too), indices and weights in [0, beta_max] are fixed before independent exact Haar rotations and uniform shifts, the mean mass of the lack is at most the mean of its two bounds delta and delta' summed, at independent uniform directions and indices with every weight at beta_max; the rounding of rotations and the cut of the radius are left out. | 67 |
| [`combFigures'`](Main.lean#L51) | [`CombFigures`](Statement/CombTable.lean#L40) | The comb of 128 integers, read in the unit ln 2/(3 * 2^37), lies in [0, ln 2), its level C rounds to 0.999997, and its ripple at D0 = 0.016 is at most 2^-40.5. | 37 |
| [`checkedRelease'`](Main.lean#L52) | [`CheckedRelease`](Statement/Joined.lean#L18) | For real nonces, uncut latents, the ideal exponential on the integer comb, one or more honest rests that pass the key check at D0 = 0.016 at parameters in range, and admissible challenges, the density of the nonces given the honest total, against nonces whose responses are N(0, Sigma), has a moment of order a at most e^(0.51 a^2 2^-81), for 2 <= a <= 2^28. | 129 |
| [`combConvex'`](Main.lean#L53) | [`CombConvex`](Statement/Joined.lean#L29) | On the integer comb, with an honest score theta that is N(-s^2/2, s^2), the mean mass delta(a) of the ideal exponential on [Lambda - a - theta, 0) is convex in a for every Lambda and every s >= 0.032. | 35 |
| [`moment'`](Main.lean#L54) | [`Moment`](Statement/Chain.lean#L45) | A density with mean one, within 2.01 eps of one and of variance at most 1.001 eps^2 for eps <= 2^-40.5, times 1 + tau for any tau in [0, h 2^-67.8] of mean at most 2.5 h 2^-77 (the premise on the cut radius), has a moment of order a at most e^(a (0.51 a eps^2 + 3 h 2^-77)), for 2 <= a <= 2^28 and h <= 128. | 12 |
| [`product'`](Main.lean#L55) | [`Product`](Statement/Chain.lean#L90) | If an adaptive program makes at most Qa openings and Qs releases against two hosts with discrete draws, each call bounds the first host's masses by the second's times a weight and, at openings, a factor k >= 1 (with a credit that starts at one, never passes one and is carried between calls, aborts set aside and an abort of the first host final), and the weight's moment of order a > 1 under the second host is at most some M >= 1 at a release and at most one elsewhere, then the first chance of a win with no abort is at most k^Qa M^(Qs/a) times the second to the power 1 - 1/a. | 54 |
| [`chain'`](Main.lean#L56) | [`Chain`](Statement/Chain.lean#L258) | Bookkeeping with no protocol in it: for min(T, N - T + 1) <= 128, a prime modulus of the scores, Z >= 1, a ripple of at most 2^-40.5 and an order from 2 to 2^28, if abstract games meet the hops of Table 2 of proofs/glaze.md with exact draws, each a named premise, the first game's chance of a win is at most the bound of the theorem. | 257 |
| [`chainSampled'`](Main.lean#L57) | [`ChainSampled`](Statement/Chain.lean#L262) | Bookkeeping with no protocol in it: for min(T, N - T + 1) <= 128, a prime modulus of the scores, Z >= 1, a ripple of at most 2^-40.5 and an order from 2 to 2^28, if abstract games meet the hops of Table 2 of proofs/glaze.md and its bound for samplers in fixed point, each a named premise, the first game's chance of a win is at most the bound of the first corollary. | 261 |
| [`loss'`](Main.lean#L58) | [`Loss`](Statement/Chain.lean#L282) | On the rows of Table 3 of proofs/glaze.md (T <= 20 and min(T, N - T + 1) <= 7) and the caps of the theorem there, at the order 5,975, given Qa (Z - 1) <= 0.274, a ripple of at most 2^-40.5 and a factor of at most e^(2^-16) for the grid, the factors and the power in the core term cost at most 0.465 bit against any value from 2^-192 on under the power (in the bound, the advantages against grid MLWE and SelfTargetMSIS plus a term of at least 2^-165), and the samplers at most 0.035 bit more; the outer factors R and eta and the engine's problems are not priced. | 50 |
| [`smallTerms'`](Main.lean#L59) | [`SmallTerms`](Statement/Chain.lean#L288) | On the rows of Table 3 of proofs/glaze.md and the caps of the theorem there, the engine's factor eta is below 1.0003, the statistical terms that grow with Qa sum to at most 2^-90 before the factors of the bound, and the engine's statistical term with the check of the links is at most 2^-129.7 for each run before the factor R for the key check. | 46 |
| [`noAdvantage'`](Main.lean#L60) | [`NoAdvantage`](Statement/Chain.lean#L295) | On the rows of Table 3 of proofs/glaze.md and the caps of the theorem there (2^72 attempts, 2^64 releases and 2^64 runs) with N - T + 1 <= 7, R <= 1.03, the computed bounds on Z, the ripple and the grid's factor as premises and all advantages zero, the printed bound for exact draws is at most 2^-63 up to 2^128 hash queries and at most 2^-65.5 up to 2^64; the count includes honest calls, so the other caps are not reached at 2^64, and Glaze.Proof.noAdvantageCounted keeps the second figure up to 2^120. | 79 |
| [`noAdvantageCounted`](Proof/Counted.lean#L10) |  | Under the premises of Glaze.noAdvantage' the printed bound for exact draws is at most 2^-65.5 up to 2^120 hash queries, honest calls included, which leaves 2^48 for each of 2^72 attempts. | 73 |
| [`all_sign`](Witness/Larger.lean#L19) |  | At 17 of 25 with all 25 signing, the rests of the nine signers outside the corrupt set sum to the hidden piece plus the offset, over the rationals. | 18 |
| [`even_modulus_fails`](Witness/Larger.lean#L34) | [`Splits`](../RimeWider/Statement.lean#L311) | Control: at 1 of 2 with both signing, modulo 2, the even shares do not sum to the piece. | 10 |
| [`too_few_fails`](Witness/Larger.lean#L46) |  | Control: at 2 of 2 with the corrupt party signing alone, the hidden piece is missing from the sum. | 20 |
| [`masks_played`](Witness/Masked.lean#L53) |  | With two honest signers under one label, the first answer is uniform and the second completes the sum of the answers to the sum of the two values. | 49 |
| [`single_use_needed`](Witness/Masked.lean#L98) |  | Control: with no rule of single use, the protocol and the simulator differ in every finite abelian group of two or more elements. | 54 |
| [`release_meets`](Witness/Verifiers.lean#L95) |  | With four members, two cheaters in a row, two checkers for each proof and scores modulo 7, a release meets all premises of the true total, and its total holds. | 115 |
| [`one_verifier_fewer`](Witness/Verifiers.lean#L110) |  | Control: with one checker against two cheaters in a row a false total is released, and with two checkers it is not. | 112 |
| [`list_out_of_label`](Witness/Verifiers.lean#L125) |  | Control: with the score list out of the label and no cheater, the coordinator has each member answer on a false total. | 101 |
| [`own_pair_unchecked`](Witness/Verifiers.lean#L141) |  | Control: with no check of the own pair and two cheaters after an honest member, all other checks pass under one label on a false total. | 106 |
| [`toss_fits`](Witness/Verifiers.lean#L164) | [`Premises`](Statement/Verifiers.lean#L245) | Control: with four members and scores modulo 7, all premises of the true total hold, the toss fits a false sum and the total is false, so the exception for such a toss is needed. | 114 |
| [`chance_reached`](Witness/Verifiers.lean#L173) |  | One pool with one false sum meets a fitting toss with chance exactly 7^-4, so the bound over pools is reached. | 24 |
| [`alone_meets`](Witness/OneView.lean#L14) |  | One honest member among four checks the three other proofs, meets the premises on one view and holds a true total. | 100 |
| [`own_pairs_needed`](Witness/OneView.lean#L28) | [`Honest`](Statement/Verifiers.lean#L230) | Control: if replies in honest names are accepted unread, a member passes all checks on a false total. | 101 |
| [`challenge_admissible`](Witness/KeyCheck.lean#L87) |  | A concrete challenge with 49 coefficients in {-1, 1} and zeros elsewhere is admissible at squared length 49 and threshold 44.76. | 16 |
| [`row_passes`](Witness/KeyCheck.lean#L113) | [`InRange`](Statement/KeyCheck.lean#L90) | A rest of 11 nonzero constant polynomials passes the key check at B = 0.089 and D0 = 0.016 of the row 8 of 8, with deviations 40,658 and 7,247, the row's totals over the root of 8 (the design's second deviation is 6,852, after the rounding of the commitments is taken out). | 47 |
| [`admissible_needed`](Witness/KeyCheck.lean#L172) | [`InRange`](Statement/KeyCheck.lean#L90) | Control: a rest passes the check with kappa = 3 + X + X^-1 and B = 31, and the challenge of 49 ones in a row has &#124;kappa c&#124; above B. | 70 |
| [`signers_met`](Witness/Attempt.lean#L26) | [`Signers`](Statement/Attempt.lean#L51) | Two signers of the smallest size, with a nonzero shift of the response, meet the premises on honest signers at D0 = 1. | 31 |
| [`large_ripple_fails`](Witness/Attempt.lean#L58) | [`NearOne`](Statement/Attempt.lean#L66) | Control: on two points of positive mass, some weights with a ripple of at most eps = 0.9, divided by their mean, miss at least one of the three bounds (mean one, within 2.01 eps of one, variance at most 1.001 eps^2). | 3 |
| [`meanLack_premises`](Witness/Lack.lean#L44) |  | The premises on the mean of the lack hold together for a table of 128 distinct entries, deviation two, a Haar rotation in dimension 257 and seven cheaters with B = 0.1. | 20 |
| [`lack_needed`](Witness/Lack.lean#L64) |  | Control: with a chain of 13 bits, one table entry and no spread of the scores, the ideal exponential has mass on [-1, 0) where the true terms have none. | 10 |
| [`no_spread_not_convex`](Witness/Lack.lean#L107) |  | Control: with one table entry and no spread of the scores the mass delta is a step function and is not convex. | 10 |
| [`hopsMet`](Witness/Chain.lean#L260) | [`InRange`](Statement/Chain.lean#L173) | At the row 8 of 8 with 2^128 hash queries, the caps on the other counts, SelfTargetMSIS at 2^-98 and the PRF at 2^-127, which leaves room for searches among the challenges and among keys of 256 bits, and the four LWE problems at 2^-192, toy games with no protocol in them meet all premises of the chain with a win of positive chance, and the bound is at most 2^-62; for the key this value is nominal, since the linear rule of security/margins.md puts its term near 2^-55 at these calls in the model Core, where it leads (estimated). | 314 |
| [`creditUsed`](Witness/Chain.lean#L315) | [`Steps`](Statement/Chain.lean#L80) | A run of one opening and one release meets the bounds on single calls with a credit of 2/3 and a weight that is not constant, and with no credit the bound on its release fails. | 73 |
| [`abortsAllowed`](Witness/Chain.lean#L384) |  | Some run meets the bounds on single calls at the factor one with chances 3/4 and 1 of a win with no abort against the first and the second host, so the first may abort alone, and some run meets them at the factor 5/4 with chances 1 and 4/5, so the factor is reached. | 45 |
| [`factorReached`](Witness/Chain.lean#L405) | [`Dealt`](Statement/Chain.lean#L185) | Control: where half of the keys pass and each passing key is a win, the factor R = 2 is reached. | 11 |
| [`momentNeeded`](Witness/Chain.lean#L430) |  | Control: the product fails without its premise on the moment of the weight. | 45 |
| [`rowMet`](Witness/Figures.lean#L53) | [`OnRows`](Statement/Chain.lean#L271) | The terms of the row 14 of 20 at the caps on the counts lie on the rows and in the range of the chain together. | 57 |
| [`lossNeedsSmallLack`](Witness/Figures.lean#L63) |  | Control: on the row 14 of 20 with Qa (Z - 1) = 1, the factors and the power cost more than 0.465 bit at 2^-192. | 52 |
| [`queriesMatter`](Witness/Figures.lean#L99) | [`OnRows`](Statement/Chain.lean#L271) | With no advantage and the other counts at their caps, the bound on the row 14 of 20 is at most 2^-65.5 up to 2^120 hash queries, which leaves honest code 2^48 for each attempt, and at the cap of 2^180 hash queries it passes 2^-12. | 96 |
| [`even_table_fails`](Witness/CombTable.lean#L50) |  | Control: a table of 128 evenly spaced entries has a ripple above 2^-11 at D0 = 0.016, and so misses the bound 2^-40.5. | 10 |
| [`checked_met`](Witness/Joined.lean#L11) | [`InRange`](Statement/KeyCheck.lean#L90) | One signer with B = 0.089 and deviations 40,658 and 7,247 (the totals of the row 8 of 8 over the root of 8; the design's second is 6,852), a rest of constant polynomials and a challenge of 49 signs meets the premises on a checked release: the key check at D0 = 0.016 and an admissible challenge. | 55 |
| [`proved_met`](Witness/Joined.lean#L16) |  | In the scene with three cheaters among four members, the proved total is the coin plus the honest score plus an integer in [0, 3], in a field of 7. | 73 |

## Anchor

[15 theorems](Anchor/THEOREMS.md)

## BlockKeys

[13 theorems](BlockKeys/THEOREMS.md)

## Centred

[223 theorems](Centred/THEOREMS.md)

## Committees

[38 theorems](Committees/THEOREMS.md)

## Counted

[22 theorems](Counted/THEOREMS.md)

## Counters

[2 theorems](Counters/THEOREMS.md)

## Falls

[36 theorems](Falls/THEOREMS.md)

## Families

[16 theorems](Families/THEOREMS.md)

## Finer

[294 theorems](Finer/THEOREMS.md)

## Game

[635 theorems](Game/THEOREMS.md)

## Joined

[135 theorems](Joined/THEOREMS.md)

## Lasting

[83 theorems](Lasting/THEOREMS.md)

## Links

[44 theorems](Links/THEOREMS.md)

## Menu

[53 theorems](Menu/THEOREMS.md)

## ReadsOn

[13 theorems](ReadsOn/THEOREMS.md)

## Samples

[56 theorems](Samples/THEOREMS.md)

## SetCounts

[47 theorems](SetCounts/THEOREMS.md)

## Vole

[29 theorems](Vole/THEOREMS.md)
