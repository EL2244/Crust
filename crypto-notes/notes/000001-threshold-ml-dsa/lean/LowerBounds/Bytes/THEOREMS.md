# Theorems of this folder

Design or topic: Lower bounds.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Early

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`bound`](Early/Main.lean#L4) | [`Bound`](Early/Statement.lean#L40) | If the product with the challenge is one to one, the key part is drawn apart from the view, the measure of the shown response lies under J times the shift of a distribution that reads no key part, passes land among at most Omega points that the view fixes, and a simulation from the view falls short of this measure by a mean mass of at most xi1 and passes it by at most xi2, then a rate of a + xi1 or more gives a^(2 nu) <= J^nu Omega kappa_nu (a + xi2)^nu for nu >= 1. | 37 |
| [`rows`](Early/Main.lean#L5) | [`Rows`](Early/Statement.lean#L51) | For a key part uniform on [-4, 4]^1280 and a nonzero challenge, at the rates, errors, factors J and further bits that Table 1 of proofs/lower-bounds/signer-bytes-inside.md gives for games in the proofs of Rime (2 <= T <= N <= 5), unaided Moulin and Graupel (17 and 128 signers), some set of outputs has at least 2^(8 bytes + further + 1) points for bytes of 1,007 to 1,021, 1,038 and 973, and 1,112 and 1,091; that these games have such a view is not stated. | 46 |
| [`met`](Early/Witness.lean#L29) |  | Witness: the standard's nonce and test on z meet the premises of all rows for each J >= 1, with no error, a rate of 3/5 or more and at most 2^25600 outputs. | 55 |
| [`factor_needed`](Early/Witness.lean#L60) |  | Control: at J = 2 a toy game always passes with one output and no error, meets the bound with equality, and breaks it without the factor J. | 50 |

## Exact

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`gridSum`](Exact/Main.lean#L4) | [`GridSum`](Exact/Statement.lean#L26) | Adding a box of side D to a set of at most rho^n grid points multiplies its size by (1 + D/rho)^n or more. | 6 |
| [`exactBound`](Exact/Main.lean#L5) | [`ExactBound`](Exact/Statement.lean#L73) | If the product with the challenge is additive and one to one on Z^n, the hidden key part is independent of the view and the nonce, a passing response lies among at most rho^n points that the view fixes, and its measure has an exact simulation with no key for a hidden key part that fills a box of side D and is independent of the view and the nonce, then an attempt passes with chance at most (1 + D/rho)^-n. | 43 |
| [`mldsa65`](Exact/Main.lean#L6) | [`Mldsa65`](Exact/Statement.lean#L82) | At 1,280 coefficients over the integers and a nonzero challenge, with code that forms the response without reading t or w, a hidden key part that can take every point of [-4, 4]^1280 and is independent of the nonce and of what this code reads apart from messages after the challenge, and an exact simulation with no key, at most 2,021 bytes after the challenge, counted over all that reaches the other signers, give a pass rate under 1/5 and at most 1,996 bytes one under 1/6; seven more rows, four of them for a part on [-1, 1], give other limits. | 53 |
| [`box_meets`](Exact/Witness/Box.lean#L41) | [`Sound`](Exact/Statement.lean#L56) | Rejection on a box meets the premises and the bound with equality. | 49 |
| [`key_free_needed`](Exact/Witness/Box.lean#L89) | [`Sound`](Exact/Statement.lean#L56) | An attempt that never rejects meets the other premises and breaks the bound. | 44 |
| [`mldsa_met`](Exact/Witness/Box.lean#L72) |  | At 1,280 coefficients and the challenge 1, rejection on a box meets the premises of the row for 2,021 bytes and passes with chance above 0.199. | 56 |
| [`fewStrings`](Exact/Main.lean#L7) | [`FewStrings`](Exact/Statement.lean#L68) | A function of at most l bits takes at most 2^(l+1) values. | 3 |

## Leak

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`oneChallenge`](Leak/Main.lean#L6) | [`OneChallenge`](Leak/Statement.lean#L46) | With no rejection and a nonce y independent of u, a response y + c u that takes at most W values leaks at least (h - log W) / n about u, where h is the entropy of a sum of n + 1 draws of u and c is one to one. | 23 |
| [`freshChallenges`](Leak/Main.lean#L7) | [`FreshChallenges`](Leak/Statement.lean#L54) | With no rejection and nonces y of one distribution, drawn independently of a key part u of finite support, if the response y + c0 u takes at most W values, the leaks about u under further challenges c1, ..., ck add up to at least H(c0 u0 + c1 u1 + ... + ck uk) - log W, for independent draws ui of the key part. | 23 |
| [`atMldsa`](Leak/Main.lean#L8) | [`AtMldsa`](Leak/Statement.lean#L60) | With no rejection and a nonce y independent of s1, a response z = y + c s1 over the integers that takes at most W values leaks at least (h - log W) / n about s1 for each nonzero challenge c, where h is the entropy of a sum of n + 1 draws of s1. | 28 |
| [`wraps`](Leak/Witness.lean#L20) | [`IsDist`](Leak/Statement.lean#L18) | Witness: modulo 2, with a uniform bit as key part and c the identity, a response that wraps under a uniform nonce leaks nothing and meets the bound with equality. | 18 |
| [`injective_needed`](Leak/Witness.lean#L27) |  | Control: if c is the zero map, a response that takes one value fails the bound on the leak of one response, so c must be one to one. | 16 |
| [`times_exists`](Leak/Witness.lean#L38) |  | The product with a challenge is an additive map. | 7 |
| [`responseEntropy`](Leak/Main.lean#L5) | [`ResponseEntropy`](Leak/Statement.lean#L38) | With no rejection and a nonce y independent of u, both of finite support, a response z = y + c u leaks at least (h - H(z)) / n about u, where h is the entropy of a sum of n + 1 draws of u and c is one to one. | 22 |

## Spectral

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`core`](Spectral/Main.lean#L4) | [`Core`](Spectral/Statement.lean#L28) | If c is one to one and y is independent of u, then on a finite set O the mean overlap of parts of the measures of y + c u with any measure S free of u, raised to the power 2 nu, is at most &#124;O&#124; kappa_nu S(O)^nu for nu >= 1, where kappa_nu is the chance that two sums of nu draws of u are equal. | 18 |
| [`keyFree`](Spectral/Main.lean#L5) | [`KeyFree`](Spectral/Statement.lean#L65) | If the product with the challenge is one to one, the key part is drawn apart from the view up to a test on it, and the nonce is independent of the key part given the view, a simulation that reads no key part, with error xi at most p, of attempts that pass with chance p and land in sets of at most Omega points that the view fixes gives (rho (p - xi))^(2 nu) <= Omega kappa_nu p^nu for nu >= 1, where a test on the key passes with chance at least rho at each view and kappa_nu is the chance that two sums of nu untested key parts are equal. | 45 |
| [`mldsa65`](Spectral/Main.lean#L6) | [`Mldsa65`](Spectral/Statement.lean#L78) | For ML-DSA-65 over the integers with a nonzero challenge, code that forms the response without reading t or w, a hidden key part that is uniform on [-4, 4]^1280 and independent of the nonce given what this code reads apart from messages after the challenge, and a simulation free of the key with error at most p/100, some set of outputs has at least 2^8680, 2^8582 or 2^7342 points when p is at least 1/5, 1/6 or 2^-10, and at least 2^8570 when p is at least 1/6 under a key test that passes with chance at least 0.99 at each value of what this code reads. | 51 |
| [`met`](Spectral/Witness/Main.lean#L39) |  | A one-dimensional attempt with an exact simulation meets the bound with equality. | 56 |
| [`injective_needed`](Spectral/Witness/Main.lean#L51) |  | Control: if the challenge maps every key part to zero, the bound on the mean overlap of shifted nonce measures with a measure free of the key fails. | 17 |
| [`simulation_needed`](Spectral/Witness/Main.lean#L73) |  | An attempt that never rejects breaks the bound with no error, so the simulation is needed. | 50 |
| [`standard_met`](Spectral/Witness/Standard.lean#L79) | [`Stock`](Spectral/Statement.lean#L72) | Witness: FIPS 204's nonce and test on z, under any distribution of nonzero challenges whose coefficients sum to at most 49 in size, meet the premises of the rows for ML-DSA-65 with no error, a rate of 3/5 or more and at most 2^25600 outputs. | 68 |
| [`challenge_exists`](Spectral/Witness/Standard.lean#L93) |  | Witness: a challenge of 49 signs exists. | 2 |
| [`hidden_needed`](Spectral/Witness/Standard.lean#L114) |  | Control: with the standard's key, nonce and test, a view that holds key and nonce has an exact simulation, a rate of 3/5 or more and one output, so the view must leave the key part hidden. | 62 |
| [`simulation_needed_at_size`](Spectral/Witness/Standard.lean#L146) | [`Stock`](Spectral/Statement.lean#L72) | Control: with a hidden stock key part, no nonce and no rejection, an attempt always passes on at most 2^4059 outputs, so the rows need the simulation. | 62 |
| [`apart_needed`](Spectral/Witness/Standard.lean#L156) |  | Control: a nonce equal to minus the key part breaks the core inequality, so the nonce must be drawn apart from the key part. | 17 |
