-- Counterpart under static corruption: `MoulinMajority.Proof.Check.Num`.
import MoulinMajority.Adaptive.Static.Model.Task
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
set_option exponentiation.threshold 400
open Classical Finset Moulin.Proof
open Common (q)
open scoped ENNReal

theorem check_figure : ((2 ^ 22 + 6366 : ℕ) : ℝ) / (P : ℝ) ^ 8 + ((2 ^ 18 : ℕ) : ℝ) / (q : ℝ) ^ 16 < 2 ^ (-329.2 : ℝ) := by
  have e : (2 : ℝ) ^ (-329.2 : ℝ) = 2 ^ (0.8 : ℝ) / 2 ^ 330 := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub two_pos]; norm_num
  have b : (1.74 : ℝ) ≤ 2 ^ (0.8 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (0.8 : ℝ)), ← Real.rpow_mul (by norm_num),
      show (0.8 : ℝ) * (5 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [e]
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right b (by positivity))
  norm_num [P, q]
theorem check_error {n0 n1 n2 nq : ℕ} (h0 : n0 ≤ 2 ^ 22) (h12 : n1 + n2 ≤ 6366) (hq : nq ≤ 2 ^ 18) :
    (n0 : ℝ≥0∞) / (P : ℝ≥0∞) ^ 8 + (n1 : ℝ≥0∞) / (P : ℝ≥0∞) ^ 8 + (n2 : ℝ≥0∞) / (P : ℝ≥0∞) ^ 8 +
      (nq : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16 ≤ .ofReal (2 ^ (-329.2 : ℝ)) := by
  rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same, ← Nat.cast_add, ← Nat.cast_add]
  calc _ ≤ ((2 ^ 22 + 6366 : ℕ) : ℝ≥0∞) / (P : ℝ≥0∞) ^ 8 + ((2 ^ 18 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16 :=
        add_le_add (ENNReal.div_le_div_right (Nat.cast_le.2 (by omega)) _) (ENNReal.div_le_div_right (Nat.cast_le.2 hq) _)
    _ = .ofReal (((2 ^ 22 + 6366 : ℕ) : ℝ) / (P : ℝ) ^ 8 + ((2 ^ 18 : ℕ) : ℝ) / (q : ℝ) ^ 16) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by norm_num [P]),
          ENNReal.ofReal_div_of_pos (by norm_num [q]), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal check_figure.le
end MoulinMajority.Adaptive
