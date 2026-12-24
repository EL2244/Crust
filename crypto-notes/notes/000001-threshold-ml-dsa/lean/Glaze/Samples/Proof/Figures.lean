import Glaze.Samples.Proof.Polynomial

/-! # The figures -/

noncomputable section

namespace Glaze.Samples

theorem two_rpow_neg (n : ℕ) : (2 : ℝ) ^ (-(n : ℝ)) = 1 / 2 ^ n := by
  rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div]

set_option exponentiation.threshold 600 in
theorem figures : Figures := by
  refine ⟨⟨prime_P, by norm_num [P]⟩, ⟨Lasting.Witness.prime_late, by norm_num [Q]⟩, ?_, ?_, ?_, by norm_num, by norm_num,
    fun R hR => ?_, fun N T R hT hN h32 hR => ?_⟩
  · rw [div_le_iff₀ (by norm_num [P]), ← div_le_iff₀' (by positivity), ← Real.rpow_sub two_pos]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le,
      show ((19.4 : ℝ) - -200.1) * (2 : ℕ) = (439 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num [P]
  · rw [div_le_iff₀ (by norm_num [Q]), ← div_le_iff₀' (by positivity), ← Real.rpow_sub two_pos]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ ((527 : ℕ) : ℝ) by norm_num)).trans ?_
    rw [Real.rpow_natCast]
    norm_num [Q]
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le,
      show (-219.5 : ℝ) * (2 : ℕ) = -((439 : ℕ) : ℝ) by norm_num, two_rpow_neg]
    norm_num [P]
  · have h1 : ((R * 9 : ℕ) : ℝ) ≤ 9216 := by exact_mod_cast (by omega : R * 9 ≤ 9216)
    have h2 : (1.13 : ℝ) ≤ 2 ^ (0.2 : ℝ) := le_rpow 5 1 (by norm_num) (by norm_num) (by norm_num)
    rw [show (-82.8 : ℝ) = 0.2 - (83 : ℕ) by norm_num, Real.rpow_sub two_pos, Real.rpow_natCast,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    norm_num at h1 h2 ⊢
    linarith
  · have h1 : R * (N - T + 1) * (T - 1) ≤ 2 ^ 18 := by
      refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul hR (show N - T + 1 ≤ 33 - T by omega))).trans ?_
      have : T ≤ 32 := by omega
      interval_cases T <;> norm_num
    have h2 : ((R * (N - T + 1) : ℕ) : ℝ) * (T - 1 : ℕ) ≤ 2 ^ 18 := by exact_mod_cast h1
    rw [show (-82 : ℝ) = -((82 : ℕ) : ℝ) by norm_num, two_rpow_neg, div_le_iff₀ (by positivity)]
    exact h2.trans (by norm_num)

end Glaze.Samples

end
