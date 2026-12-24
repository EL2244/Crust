import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Missing mass. -/
namespace ScanCombinatorics
open Finset

/-- **Missing mass.** -/
theorem missing_mass {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    x * (1 - x) ^ m ≤ 1 / (Real.exp 1 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have a : (1 - x) ^ m ≤ Real.exp (-(m * x)) := by
    rw [← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) m
  have b : m * x ≤ Real.exp (m * x - 1) := by linarith [Real.add_one_le_exp (m * x - 1)]
  have c : Real.exp (m * x - 1) * Real.exp (-(m * x)) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; simp; ring
  rw [le_div_iff₀ (by positivity)]
  calc x * (1 - x) ^ m * (Real.exp 1 * m) = m * x * (1 - x) ^ m * Real.exp 1 := by ring
    _ ≤ Real.exp (m * x - 1) * Real.exp (-(m * x)) * Real.exp 1 := by
        have : 0 ≤ (1 - x) ^ m := pow_nonneg (by linarith) m
        gcongr
    _ = 1 := c

/-- the missing-mass sum -/
theorem missing_mass_sum {α : Type*} (R : Finset α) (P : α → ℝ) (hP : ∀ x ∈ R, 0 ≤ P x ∧ P x ≤ 1)
    {m T : ℕ} (hm : 1 ≤ m) (hT : R.card ≤ T) :
    ∑ x ∈ R, P x * (1 - P x) ^ m ≤ T / (2.7 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hT' : (R.card : ℝ) ≤ T := by exact_mod_cast hT
  calc _ ≤ ∑ _x ∈ R, 1 / ((2.7 : ℝ) * m) := sum_le_sum fun x hx =>
        (missing_mass (hP x hx).1 (hP x hx).2 hm).trans (by gcongr)
    _ = R.card / (2.7 * m) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr
end ScanCombinatorics
#print axioms ScanCombinatorics.missing_mass
#print axioms ScanCombinatorics.missing_mass_sum
