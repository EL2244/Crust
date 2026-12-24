import Common.MLDSA
/-! # Rounding is not linear

The signer hashes the high bits of its commitment `w = A y`. Two plain facts make this step hard to share. The low bits
of `w` must stay hidden, since they show the key. And the high bits of a sum do not follow from the high bits of its
terms, so parties cannot round their own pieces of `w`. -/
noncomputable section
namespace LowerBounds.Reductions
open Common

/-- With `w = A y`, `z = y + c s₁` and `t = A s₁ + s₂`, anyone who sees all of `w` and the response `z` computes
`c s₂ = w - (A z - c t)`. -/
def OpenCommitmentShowsKey : Prop :=
  ∀ (A : Mat) (s : Pair) (y : Vec 5 Fq) (c : Fin 256 → ℤ),
    scale c (modq s.2) = A.app y - (A.app (y + scale c (modq s.1)) - scale c (image A s))

/-- HighBits of FIPS 204 (Algorithm 37) on one coefficient. -/
def hb (r : Fq) : ZMod 16 := useHint false r

/-- No rule computes the high bits of a sum from the high bits of its two terms. -/
def HighBitsNotAdditive : Prop := ¬ ∃ f : ZMod 16 → ZMod 16 → ZMod 16, ∀ a b : Fq, hb (a + b) = f (hb a) (hb b)

/-- The rule fails in each pair of cells: whatever the high bits `u` and `v` of the two terms, the high bits of the sum
take three values, `u + v` and its two neighbours. -/
def CarryInEachCell : Prop :=
  ∀ u v : ZMod 16, ∀ e ∈ ({-1, 0, 1} : Set (ZMod 16)), ∃ a b : Fq, hb a = u ∧ hb b = v ∧ hb (a + b) = u + v + e

end LowerBounds.Reductions
