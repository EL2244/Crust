import Ml87.Glaze.Moulin.Proof.Engine.SoundPlan
-- A copy of `Moulin.Proof.Engine.SoundTotal`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Sound
open scoped ENNReal

theorem choose_128_32 : Nat.choose 128 32 = 1477806921502280666682474774300 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
  norm_num [Nat.factorial]

theorem two_rpow_034 : (2 : ℝ) ^ (0.34 : ℝ) ≤ 12658 / 10000 := by
  refine le_of_pow_le_pow_left₀ (n := 50) (by norm_num) (by norm_num) ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (0.34 : ℝ)), ← Real.rpow_mul (by norm_num),
    show (0.34 : ℝ) * ((50 : ℕ) : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem two_rpow_026 : (1197 / 1000 : ℝ) ≤ (2 : ℝ) ^ (0.26 : ℝ) := by
  refine le_of_pow_le_pow_left₀ (n := 50) (by norm_num) (by positivity) ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (0.26 : ℝ)), ← Real.rpow_mul (by norm_num),
    show (0.26 : ℝ) * ((50 : ℕ) : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem two_rpow_13666 : (2 : ℝ) ^ (-136.66 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 137 * (12658 / 10000) := by
  rw [show (-136.66 : ℝ) = -((137 : ℕ) : ℝ) + 0.34 by norm_num, Real.rpow_add (by norm_num),
    Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  exact mul_le_mul_of_nonneg_left two_rpow_034 (by positivity)

theorem two_rpow_13074 : (2 : ℝ)⁻¹ ^ 131 * (1197 / 1000) ≤ (2 : ℝ) ^ (-130.74 : ℝ) := by
  rw [show (-130.74 : ℝ) = -((131 : ℕ) : ℝ) + 0.26 by norm_num, Real.rpow_add (by norm_num),
    Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  exact mul_le_mul_of_nonneg_left two_rpow_026 (by positivity)

theorem total : Total := by
  unfold Total pow2
  have e1 : (3 : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-136.66 : ℝ)) = ENNReal.ofReal (3 * (2 : ℝ) ^ (-136.66 : ℝ)) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  have e2 : (3 : ℝ≥0∞) / (π2 : ℝ≥0∞) ^ 4 = ENNReal.ofReal (3 / (π2 : ℝ) ^ 4) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]; simp
  have e3 : (1 : ℝ≥0∞) / (q : ℝ≥0∞) ^ 3 = ENNReal.ofReal (1 / (q : ℝ) ^ 3) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]; simp
  have e4 : (1 : ℝ≥0∞) / ((Nat.choose 128 32 * 2 ^ 32 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (1 / ((1477806921502280666682474774300 * 2 ^ 32 : ℕ) : ℝ)) := by
    rw [choose_128_32, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]; simp
  rw [e1, e2, e3, e4, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := two_rpow_13666
  have h2 := two_rpow_13074
  have h3 : 3 * ((2 : ℝ)⁻¹ ^ 137 * (12658 / 10000)) + (3 / (π2 : ℝ) ^ 4 + 1 / (q : ℝ) ^ 3) +
      1 / ((1477806921502280666682474774300 * 2 ^ 32 : ℕ) : ℝ) ≤ (2 : ℝ)⁻¹ ^ 131 * (1197 / 1000) := by
    norm_num [π2, q, P]
  linarith
end Moulin.Engine.Sound
