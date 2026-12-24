import Ml87.Common.Tools.EntropyClash
import Ml87.Common.Tools.EntropyGauss
-- A copy of `Common.Tools.Entropy` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A numerical bound for the min-entropy of high bits -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {α : Type}
namespace Entropy
def eps : ℝ≥0∞ := 2⁻¹ ^ 1001
theorem eps_ne_zero : eps ≠ 0 := by simp [eps]
theorem eps_ne_top : eps ≠ ⊤ := by simp [eps]

theorem numbers : eps + eps⁻¹ * ((1 / 8) ^ 7 + (1 / 4) ^ 8) ^ 256 ≤ (2⁻¹ : ℝ≥0∞) ^ 1000 := by
  have two : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) + 2⁻¹ ^ (n + 1) = 2⁻¹ ^ n := fun n => by
    rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have anti : ∀ m n : ℕ, n ≤ m → (2⁻¹ : ℝ≥0∞) ^ m ≤ 2⁻¹ ^ n := fun m n h =>
    pow_le_pow_right_of_le_one' (by simp) h
  have e8 : (1 / 8 : ℝ≥0∞) = 2⁻¹ ^ 3 := by rw [← ENNReal.inv_pow]; norm_num
  have e4 : (1 / 4 : ℝ≥0∞) = 2⁻¹ ^ 2 := by rw [← ENNReal.inv_pow]; norm_num
  have h1 : ((1 / 8) ^ 7 + (1 / 4) ^ 8 : ℝ≥0∞) ≤ 2⁻¹ ^ 11 := by
    rw [e8, e4, ← pow_mul, ← pow_mul, ← two 11]
    exact add_le_add (anti _ _ (by norm_num)) (anti _ _ (by norm_num))
  have h2 : ((1 / 8) ^ 7 + (1 / 4) ^ 8 : ℝ≥0∞) ^ 256 ≤ 2⁻¹ ^ 2002 :=
    (pow_le_pow_left' h1 _).trans (by rw [← pow_mul]; exact anti _ _ (by norm_num))
  rw [← two 1000]
  refine add_le_add le_rfl ((mul_le_mul_right h2 _).trans ?_)
  rw [show (2⁻¹ : ℝ≥0∞) ^ 2002 = eps * eps by rw [eps, ← pow_add], ← mul_assoc,
    ENNReal.inv_mul_cancel eps_ne_zero eps_ne_top, one_mul, eps]
end Entropy
open Entropy

end Common
