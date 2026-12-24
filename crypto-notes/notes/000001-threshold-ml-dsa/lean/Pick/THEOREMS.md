# Theorems of this folder

Design or topic: Glaze.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`isLaw'`](Main.lean#L6) | [`IsLaw`](Statement.lean#L102) | With at least one challenge, the joint law of the rank and the height has total chance one. | 19 |
| [`identity'`](Main.lean#L7) | [`Identity`](Statement.lean#L106) | For measurable accept sets in [0, ∞), challenge k is picked with chance 1/Z times the length of the heights at which it passes and its rank reaches. | 32 |
| [`fullHeight'`](Main.lean#L8) | [`FullHeight`](Statement.lean#L109) | For measurable accept sets in [0, ∞), challenge k passes, without the cap of its rank, on heights of total length e^θ_k times g(v_k), the integral of e^-t over its accept set. | 19 |
| [`lostHeights'`](Main.lean#L9) | [`LostHeights`](Statement.lean#L115) | For measurable accept sets in [0, ∞), the heights at which a passing challenge's rank does not reach have total length at most the sum over ranks i of (e^θ_(i) - e^τ_i)+, with θ_(i) the scores in falling order and τ_i the caps. | 28 |
| [`massIdentity'`](Main.lean#L10) | [`MassIdentity`](Statement.lean#L120) | In one attempt with exact real arithmetic, an exponential that is not cut and fixed measurable accept sets in [0, ∞), each challenge is picked with at most its ideal chance e^θ_k g(v_k)/Z, and the ideal chances exceed the true ones by at most the sum over ranks i of (e^θ_(i) - e^τ_i)+/Z in all. | 39 |
| [`byAll'`](Main.lean#L11) | [`ByAll`](Statement.lean#L126) | For any level c, the excess (e^θ - c)+ at the (i + 1)-th largest score θ is at most the sum of these excesses over all scores, divided by i + 1. | 7 |
| [`overNonce'`](Main.lean#L12) | [`OverNonce`](Statement.lean#L166) | In one attempt with exact real arithmetic, an exponential that is not cut and fixed measurable accept sets in [0, ∞), over a nonce with any positive mass function phi on a countable group, each pair of challenge k and response z has at most the ideal mass phi(z) g(v_k)/Z, and the total shortfall is at most the mean over the nonce of the sum over ranks i of (e^θ_(i) - e^τ_i)+/Z. | 58 |
| [`linearRule'`](Main.lean#L13) | [`LinearRule`](Statement.lean#L179) | For bits b_j and a rank i from 1 to J, F_k = sum of b_j up to k, less i, plus 2J(1 - b_k) is zero exactly when k is the i-th challenge whose bit is one, also modulo any P of at least 3J. | 10 |
| [`rulePicks'`](Main.lean#L14) | [`RulePicks`](Statement.lean#L186) | With b_j = 1 exactly for the challenges that pass, the sum of b_j up to k, less i + 1, plus 2J(1 - b_k) is zero exactly when rank i, counted from 0, picks challenge k. | 21 |
| [`masks'`](Main.lean#L15) | [`Masks`](Statement.lean#L191) | Values modulo P opened under uniform masks that are drawn apart from the secrets are uniform and independent of the secrets, whatever their law. | 5 |
