import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Rime.Lemmas.RenyiNumbers

def expNeg (y : ℚ) : ℚ :=
  1 / ((27182818283 / 10000000000) ^ ⌊y⌋₊ * (1 + (y - ⌊y⌋₊) + (y - ⌊y⌋₊) ^ 2 / 2 + (y - ⌊y⌋₊) ^ 3 / 6
    + (y - ⌊y⌋₊) ^ 4 / 24 + (y - ⌊y⌋₊) ^ 5 / 120))

theorem exp_neg_le {y : ℚ} (hy : 0 ≤ y) : Real.exp (-(y : ℝ)) ≤ expNeg y := by
  have hr : (0 : ℝ) ≤ y - ⌊y⌋₊ := by
    have := (Rat.cast_le (K := ℝ)).mpr (Nat.floor_le hy)
    push_cast at this
    linarith
  have h1 := Real.sum_le_exp_of_nonneg hr 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  have h2 : (27182818283 / 10000000000 : ℝ) ^ ⌊y⌋₊ ≤ Real.exp (⌊y⌋₊ : ℕ) := by
    rw [← mul_one ((⌊y⌋₊ : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith) _
  unfold expNeg
  push_cast
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  have e : Real.exp (y : ℝ) = Real.exp (⌊y⌋₊ : ℕ) * Real.exp (y - ⌊y⌋₊) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  refine mul_le_mul h2 ?_ (by positivity) (Real.exp_pos _).le
  norm_num at h1
  linarith

end Rime.Lemmas.RenyiNumbers
