import MoulinCores.Statement.Test

/-! # Sizes of the constants -/
noncomputable section
namespace MoulinCores.Tests
open Common Real

theorem bits_pos (x : ℝ) : 0 < bits x := rpow_pos_of_pos (by norm_num) _
theorem bits_anti {x y : ℝ} (h : x ≤ y) : bits y ≤ bits x := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
theorem bits_nat (n : ℕ) : bits n = 1 / 2 ^ n := by rw [bits, rpow_neg (by norm_num), rpow_natCast, one_div]
theorem bits_le (n : ℕ) {x : ℝ} (h : n ≤ x) : bits x ≤ 1 / 2 ^ n := bits_nat n ▸ bits_anti h
theorem le_bits (n : ℕ) {x : ℝ} (h : x ≤ n) : 1 / 2 ^ n ≤ bits x := bits_nat n ▸ bits_anti h

theorem level_mem {k : ℕ} (h : Scale k) : 0.08 ≤ level k ∧ level k ≤ 0.125 := by
  rcases h with rfl | rfl | rfl <;> norm_num [level, stepSize]
theorem circle_mem {k : ℕ} (h : Scale k) : 0 < circle k ∧ circle k ≤ 0.72 := by
  rcases h with rfl | rfl | rfl <;> norm_num [circle, stepSize]
/-- `p̄₀`. -/
def topRate (k : ℕ) : ℝ := exp (-level k + bits 17)
theorem topRate_mem {k : ℕ} (h : Scale k) : 1 / 2 ≤ topRate k ∧ topRate k ≤ 0.93 := by
  have l := level_mem h
  have b : bits 17 ≤ 1 / 2 ^ 17 := bits_le 17 (by norm_num)
  have b0 := bits_pos 17
  constructor
  · have := add_one_le_exp (-level k + bits 17)
    unfold topRate; linarith
  · have e := add_one_le_exp (level k - bits 17)
    have : topRate k * exp (level k - bits 17) = 1 := by rw [topRate, ← exp_add]; simp
    have p : 0 < topRate k := exp_pos _
    nlinarith
/-- `ε`. -/
def wholeError : ℝ := testError + bits 69.5 + 2 * bits 68.7 + bits 100
theorem loss_eq (k : ℕ) (α : ℝ) : loss k α =
    1.01 * (2 * α * bits 81.5 + bits 68.7 + α * wholeError ^ 2 * (1 + topRate k / (2 * (1 - topRate k)))) := rfl
theorem loss_nonneg {k : ℕ} (h : Scale k) {α : ℝ} (a : 0 ≤ α) : 0 ≤ loss k α := by
  have := topRate_mem h
  have : 0 ≤ topRate k / (2 * (1 - topRate k)) := div_nonneg (by linarith) (by linarith)
  have := bits_pos 81.5; have := bits_pos 68.7
  rw [loss_eq]; positivity

end MoulinCores.Tests
