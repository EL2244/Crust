import Graupel.Checked.Statement
/-! The premise on keys can be met, the bound is reached, and L must be invertible. -/
namespace Graupel.Checked

/-- The premise on keys holds for a uniform key mod 3 with m = 1. -/
example (r : ℤ) : (Finset.univ.filter fun ω : Fin 3 => ((3 : ℕ) : ℤ) ∣ (ω : ℤ) - r).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have := a.isLt
  have := b.isLt
  ext
  push_cast at ha hb
  omega

/-- One uniform key mod 3, δ = 3 mod 9 and t = 3: one draw of three passes, as the bound allows. -/
example : (Finset.univ.filter fun ω : Fin 3 => (3 : ℤ) ^ 2 ∣ (ω : ℤ) * 3 - 3).card = 1 := by decide

/-- Two keys under a map of rank 1: three draws of nine pass, above the bound 1. -/
example : (Finset.univ.filter fun ω : Fin 3 × Fin 3 =>
    (3 : ℤ) ^ 2 ∣ ((ω.1 : ℤ) + ω.2) * 3 - 3).card = 3 := by decide

end Graupel.Checked
