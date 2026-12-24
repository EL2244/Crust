import CorrelatedParts.Statement.Signer
/-! # The all-live signer on correlated parts: what is new in its proof

All `N` parties sign, and a dealer gives party `i` the part `g + u i` on the grid `2⁻¹⁰ ℤ`, for one common vector `g`. The argument runs the games of the
all-live signer (`proofs/all-live.md`) with another key. These files hold the steps that read the key.
* `Parts`: Lemma 1 on the hidden sum, which is the name here for `HiddenSum`, the shortest split (`Shortest`), Proposition 3 of `proofs/correlated-parts.md`, and the redraw of Game 3.
* `Embed`: Game 11, from the hidden sum to MLWE with continuous errors, and the premise of the lift of `RoomLocal`.
* `Rows` and `Signer`: Check and Accept, the two costs of Game 9, the premises on numbers at eight rows with their stored tables, and key-only forgery under a dealt key.

The end for the key is MLWE with continuous errors at the widths 7.34 and 1.503, an assumption of its own, beside ML-DSA-65's SelfTargetMSIS. No claim on these rows ends at ML-DSA-65's MLWE.

*Taken as given.* One dealer deals once and forgets. A party gets its part alone, and a common vector serves one key. The types give these for free. More deals
cost their number as a factor, which is not stated.

*Left out here.* The game with sessions, so no claim here bounds a forger that sees a session.
Also the samplers (draws are exact), parcels with the IND-CPA of ML-KEM, seals, heads and masks, the tests on inputs of steps, restarts, the sum of the costs
over sessions outside `Lost`, the rate `π` at which draws pass, that an honest run signs, the strong form, adaptive corruption,
quantum queries, dealing by each party, prices and attempts. The witnesses hold a control on a shown common vector, and treat a common vector in two keys and a
thirteenth corrupt party as arithmetic on the variance of Lemma 1. -/
