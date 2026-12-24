import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card

/-!
# Orders of zeros and poles, in the abstract

What the bounds on periodic programs use of an elliptic curve: every point gives an order of vanishing, a function
has as many zeros as poles, and doubling takes four points to each point without ramification.
`NistP.Formulas.LowerBound.PlacesCurve` builds these data for a curve.
-/
namespace NistP.LowerBound

universe u

/-- Points `P` with orders `ord` on the field `F`, and a map `dbl` of points whose pull-back is `σ`. -/
structure Places {k F : Type*} [Field k] [Field F] [Algebra k F] (σ : F →ₐ[k] F) where
  P : Type u
  ord : P → F → ℤ
  ord_mul : ∀ Q {f g : F}, f ≠ 0 → g ≠ 0 → ord Q (f * g) = ord Q f + ord Q g
  ord_add : ∀ Q {f g : F}, f ≠ 0 → g ≠ 0 → f + g ≠ 0 → min (ord Q f) (ord Q g) ≤ ord Q (f + g)
  ord_const : ∀ Q {c : k}, c ≠ 0 → ord Q (algebraMap k F c) = 0
  finite : ∀ {f : F}, f ≠ 0 → (Function.support fun Q => ord Q f).Finite
  sum_ord : ∀ {f : F}, f ≠ 0 → ∑ᶠ Q, ord Q f = 0
  dbl : P → P
  card_fiber : ∀ Q, (dbl ⁻¹' {Q}).ncard = 4
  ord_map : ∀ Q {f : F}, f ≠ 0 → ord Q (σ f) = ord (dbl Q) f

end NistP.LowerBound
