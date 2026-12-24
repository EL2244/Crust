import Glaze.Lasting.Statement.Columns

/-! # The figures for 31 columns of 11 bits -/

noncomputable section

namespace Glaze.Lasting

theorem theta_le : theta 31 11 ≤ 1.01525 := by norm_num [theta]

theorem theta_nonneg : 0 ≤ theta 31 11 := by unfold theta; positivity

theorem phi_lt {V f : ℕ} {c : ℝ} (hc : 0 < c) (h : V * 2.1812 ^ f < c ^ 11) : phi V f 31 11 < c := by
  have h0 := theta_nonneg
  have h1 : 1 + theta 31 11 ^ 11 ≤ 2.1812 := by
    have := pow_le_pow_left₀ h0 theta_le 11
    norm_num at this ⊢
    linarith
  refine (min_le_right _ _).trans_lt ?_
  rw [div_eq_mul_one_div (f : ℝ), Real.rpow_natCast_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
    one_div, Real.rpow_inv_lt_iff_of_pos (by positivity) hc.le (by norm_num), Real.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 f) (Nat.cast_nonneg V)).trans_lt h

theorem columnFigures : ColumnFigures := by
  refine ⟨?_, fun R hR => ⟨phi_lt (by norm_num) ?_, ?_⟩, fun N T R hT hN h32 hR => ⟨phi_lt (by norm_num) ?_, ?_⟩⟩
  · refine (min_le_left _ _).trans_lt ?_
    have := pow_le_pow_left₀ theta_nonneg theta_le 16
    norm_num at this ⊢
    linarith
  · have : ((9 * R : ℕ) : ℝ) ≤ 9216 := by exact_mod_cast (by omega : 9 * R ≤ 9216)
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_lt (by norm_num)
  · have h1 : ((9 * R : ℕ) : ℝ) ≤ 9216 := by exact_mod_cast (by omega : 9 * R ≤ 9216)
    have h2 : (9 / 8 : ℝ) ≤ 2 ^ ((5 : ℕ) : ℝ)⁻¹ := by
      rw [Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]
      norm_num
    rw [show (-81.8 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ - (82 : ℕ) by norm_num, Real.rpow_sub two_pos, Real.rpow_natCast,
      div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num at h1 h2 ⊢
    linarith
  · have : (((N - T + 1) * R : ℕ) : ℝ) ≤ ((33 - T) * 1024 : ℕ) := Nat.cast_le.2 (Nat.mul_le_mul (by omega) hR)
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans_lt ?_
    have : T ≤ 32 := by omega
    interval_cases T <;> norm_num
  · have h1 : (N - T + 1) * R * (T - 1) ≤ 2 ^ 18 := by
      refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show N - T + 1 ≤ 33 - T by omega) hR)).trans ?_
      have : T ≤ 32 := by omega
      interval_cases T <;> norm_num
    have h2 : (((N - T + 1) * R : ℕ) : ℝ) * (T - 1 : ℕ) ≤ 2 ^ 18 := by exact_mod_cast h1
    rw [show (-81 : ℝ) = -((81 : ℕ) : ℝ) by norm_num, Real.rpow_neg two_pos.le, Real.rpow_natCast,
      div_le_iff₀ (by positivity)]
    exact h2.trans (by norm_num)

end Glaze.Lasting

end
