import Quantum.Proof.Compressed.LiftDefs

/-! # Inequalities between real numbers -/

open Classical Finset
open scoped ComplexConjugate

namespace Compressed

theorem minkowski3 {ι : Type} [Fintype ι] (x y z : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hz : ∀ i, 0 ≤ z i) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∑ i, (α * √(x i) + β * √(y i) + √(z i)) ^ 2 ≤
      (α * √(∑ i, x i) + β * √(∑ i, y i) + √(∑ i, z i)) ^ 2 := by
  have e : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → (α * √a + β * √b + √c) ^ 2 =
      α ^ 2 * a + β ^ 2 * b + c + 2 * α * β * (√a * √b) + 2 * α * (√a * √c) +
        2 * β * (√b * √c) := by
    intro a b c ha hb hc
    linear_combination α ^ 2 * Real.sq_sqrt ha + β ^ 2 * Real.sq_sqrt hb + Real.sq_sqrt hc
  rw [e _ _ _ (sum_nonneg fun i _ => hx i) (sum_nonneg fun i _ => hy i)
    (sum_nonneg fun i _ => hz i)]
  simp only [e _ _ _ (hx _) (hy _) (hz _), sum_add_distrib, ← mul_sum]
  have a1 := Real.sum_sqrt_mul_sqrt_le univ hx hy
  have a2 := Real.sum_sqrt_mul_sqrt_le univ hx hz
  have a3 := Real.sum_sqrt_mul_sqrt_le univ hy hz
  gcongr

/-- A gain in the root of the potential passes to the root of the potential plus the charges. -/
theorem sqrt_shift (x x' δ Y : ℝ) (hx : 0 ≤ x) (hx' : 0 ≤ x') (hδ : 0 ≤ δ) (hY : 0 ≤ Y)
    (h : √x' ≤ √x + δ) : √(x' + Y) ≤ √(x + Y) + δ := by
  have h1 : √x ≤ √(x + Y) := Real.sqrt_le_sqrt (by linarith)
  have h2 : x' ≤ (√x + δ) ^ 2 := by
    rw [← Real.sq_sqrt hx']; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt (add_nonneg hx hY)]

end Compressed
