import Common.Projection.Statement
/-! # The projection lemma: the figures of its two uses -/
namespace Common.Projection

theorem figures_raw_one : (2.7182818286 : ℝ) ^ 125 * ((54109 / 100000 : ℝ) ^ 256) ^ 2 ≤
    ((2 : ℝ)⁻¹ ^ 137 * (12657 / 10000)) ^ 2 := by norm_num
set_option exponentiation.threshold 600 in
theorem figures_raw_two : (2.7182818286 : ℝ) ^ 220 * (54109 / 100000 : ℝ) ^ 512 ≤
    (2 : ℝ)⁻¹ ^ 137 * (16701 / 10000) := by norm_num

theorem pow_two_frac {x : ℝ} {n m : ℕ} (hn : 0 < n) (h : x ^ n ≤ 2 ^ m) :
    x ≤ (2 : ℝ) ^ ((m : ℝ) / n) := by
  have h1 : ((2 : ℝ) ^ ((m : ℝ) / n)) ^ n = 2 ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (by exact_mod_cast hn.ne'),
      Real.rpow_natCast]
  exact le_of_pow_le_pow_left₀ hn.ne' (by positivity) (h1 ▸ h)

theorem rpow_split (a : ℝ) (m : ℕ) : (2 : ℝ) ^ (-(m : ℝ) + a) = (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ a := by
  rw [Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]

theorem figures_hold : Figures := by
  have he : ∀ n : ℕ, Real.exp (n : ℝ) ≤ (2.7182818286 : ℝ) ^ n := fun n => by
    rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le n
  constructor
  · have hL : (12657 / 10000 : ℝ) ≤ (2 : ℝ) ^ (0.34 : ℝ) := by
      have := pow_two_frac (x := 12657 / 10000) (n := 50) (m := 17) (by norm_num) (by norm_num)
      rwa [show ((17 : ℕ) : ℝ) / (50 : ℕ) = 0.34 by norm_num] at this
    rw [show (-136.66 : ℝ) = -((137 : ℕ) : ℝ) + 0.34 by norm_num, rpow_split]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hL (by positivity))
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (5 / 2 * 25) = ((125 : ℕ) : ℝ) by norm_num]
    calc Real.exp ((125 : ℕ) : ℝ) * ((54109 / 100000 : ℝ) ^ 256) ^ 2
        ≤ (2.7182818286 : ℝ) ^ 125 * ((54109 / 100000 : ℝ) ^ 256) ^ 2 :=
          mul_le_mul_of_nonneg_right (he 125) (sq_nonneg _)
      _ ≤ _ := figures_raw_one
  · have hL : (16701 / 10000 : ℝ) ≤ (2 : ℝ) ^ (0.74 : ℝ) := by
      have := pow_two_frac (x := 16701 / 10000) (n := 50) (m := 37) (by norm_num) (by norm_num)
      rwa [show ((37 : ℕ) : ℝ) / (50 : ℕ) = 0.74 by norm_num] at this
    rw [show (-136.26 : ℝ) = -((137 : ℕ) : ℝ) + 0.74 by norm_num, rpow_split,
      show (5 / 2 * 88 : ℝ) = ((220 : ℕ) : ℝ) by norm_num]
    calc Real.exp ((220 : ℕ) : ℝ) * (54109 / 100000 : ℝ) ^ 512
        ≤ (2.7182818286 : ℝ) ^ 220 * (54109 / 100000 : ℝ) ^ 512 :=
          mul_le_mul_of_nonneg_right (he 220) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ ^ 137 * (16701 / 10000) := figures_raw_two
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)

end Common.Projection
