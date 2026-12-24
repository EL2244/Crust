# One step of a random walk over a ring

These files go with Lemma W of [fixed-size merging to a capped depth](../../../notes/recursion/capped-fixed-size-merging.md). That lemma says that a walk with Gaussian ring multipliers seldom returns to the origin, as measured by a potential.

The ring is Z[X]/(X^d+1), with d a power of two, and the multipliers have independent discrete Gaussian coefficients. The theorems are variants of the lemma's clauses, for a single step at o = 1. They take norms at each complex embedding (a *place*, in the comments) and have other constants, so they do not prove the lemma as stated. The first half of W0 and W4 have no counterpart here.

`DegreeSixtyFour.lean` states them at the page's parameters: degree 64, three lanes and multipliers of width 34, a distribution that `Walk64.multipliers` constructs. A bound r0 on the potential's radius sets the scale. A step η is small if the centered lift of 2η is at most 4 r0 at every place. A point ξ is short if 2ξ is at most B at every place.

| Theorem | Clause | What it says |
|-|-|-|
| `RingWalk.ring_const_good` | W0, second half | At any degree, the potential is 1 at a short point, if B < q/2, its radius is at least √u B and its constant at least 1. |
| `Walk64.small_step` | W1 | Let q > 2^21 r0. After a small step, the mean potential is at most 1/50,000 above the potential before it, shifted by any short point with B ≤ r0, with the radius wider by √3 B and 1.17 times the constant. |
| `Walk64.large_step` | W2 | Let q also be odd, and the constant at most 2^17, which is above 1.17^73. After any other step, the mean potential is at most 1/50,000. |
| `Walk64.large_error` | W3, one lane | Let q > 2^19 Λ be odd, and let the centered lift of 4Δ have a coefficient above Λ. Then 2(y + γΔ) has a lift of size at most 4Λ at every place with probability at most 1/60. |

For comparison, the page has δ near 1/43,000, and allows 1/39 for one lane of W3. Its event in W3 is larger, so 1/60 does not bound that probability. At the page's moduli an error is large above Λ = q/4p = 2^52, so `large_error` covers lifts that are at most 2^54 at every place. The page needs all lifts of norm up to R_2 = 2^54.4, which can reach 2^56.9 at one place.

Nor can the three bounds be joined at these moduli as on the page, which applies W3 at a radius above that of small steps. If one r0 serves all 72 levels, with 2ξ as large as twice the page's noise bound, then 4 r0 is [above 2^54.7](../../../code/recursion/capped-fixed-size-merging/params.out), which exceeds 4Λ.

The other files hold the lemmas under these theorems.

- `RingModelBounds.lean` defines the potential, and proves the last three bounds at any such degree, under inequalities on the parameters (`RingWalk.ring_tail_bound`, `ring_class_bound` and `ring_coeff_lift`). The last two take a bound on the Gaussian mass of cosets, `Cls`, as a hypothesis.
- `CosetMassModel.lean` proves that bound at degree 64, for every odd modulus and a wide enough Gaussian (`CosetMass.cls`). It uses the fact that a prime ideal of odd norm there has norm at least 257.
- `GaussianPlaceSteps.lean` bounds a step at one embedding (`GaussianCoinWalk.walkC`), and the expected growth of 2 to the order of divisibility by 1 - X (`GaussianCoinWalk.ladder`).

The files build on [the shared lemmas on Gaussian sums](../../shared/gaussian-sums).
