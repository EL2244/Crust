import Glaze.Families.Statement
import Glaze.Lasting.Proof.ColumnsFigures

/-! # The figures for 31 columns of 11 bits -/

set_option exponentiation.threshold 1300

noncomputable section

namespace Glaze.Families

open Glaze.Lasting

theorem lt_root {x : ℝ} {k : ℕ} (h0 : 0 ≤ x) (h : x ^ 5 < 2 ^ k) : x < 2 ^ ((k : ℝ) / 5) := by
  rw [div_eq_mul_inv, Real.rpow_mul zero_le_two, show (5 : ℝ) = (5 : ℕ) by norm_num,
    Real.lt_rpow_inv_iff_of_pos h0 (by positivity) (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  exact h

theorem phi_le {m R f m' R' : ℕ} (hm : m ≤ m') (hR : R ≤ R') :
    Size.phi ⟨m, R, f, 31, 11⟩ ≤ m' * (1 + R' * (1.01525 ^ f - 1)) := by
  have h1 : 1 ≤ theta 31 11 := one_le_pow₀ (by norm_num)
  have h2 : 0 ≤ theta 31 11 ^ f - 1 := sub_nonneg.2 (one_le_pow₀ h1)
  have h3 := pow_le_pow_left₀ theta_nonneg theta_le f
  unfold Size.phi
  gcongr

theorem sr_le {D ε : ℝ} (hD : 1 ≤ D) (hε : 0 ≤ ε) : sr (2 ^ 104) D (2 ^ 128) ε ≤ D * (4.001 * 2 ^ 128 * ε) := by
  have a : √(2 ^ 104 * ε) ≤ 1 / 2 ^ 12 * √(D * 2 ^ 128 * ε) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 ^ 12 by positivity), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have b := Real.sq_sqrt (show 0 ≤ D * 2 ^ 128 * ε by positivity)
  have c : sr (2 ^ 104) D (2 ^ 128) ε ≤ ((1 / 2 ^ 12 + 2) * √(D * 2 ^ 128 * ε)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [mul_pow, b] at c
  have : 0 ≤ D * ε := by positivity
  nlinarith

theorem figuresClaim : Figures := by
  refine ⟨(phi_le le_rfl le_rfl).trans_lt ?_, fun R hR => (phi_le le_rfl hR).trans_lt ?_, fun P T R hT hP h32 hR =>
    (phi_le (show P - T + 1 ≤ 33 - T by omega) hR).trans_lt ?_, fun R hR D hD => ?_⟩
  · rw [show (3.6 : ℝ) = (18 : ℕ) / 5 by norm_num]
    exact lt_root (by norm_num) (by norm_num)
  · rw [show (11.4 : ℝ) = (57 : ℕ) / 5 by norm_num]
    exact lt_root (by norm_num) (by norm_num)
  · rw [show (12.2 : ℝ) = (61 : ℕ) / 5 by norm_num]
    refine lt_of_le_of_lt (b := 4600) ?_ (lt_root (by norm_num) (by norm_num))
    have : T ≤ 32 := by omega
    interval_cases T <;> norm_num
  · have h1 : Size.phi ⟨9, R, 16, 31, 11⟩ ≤ 2540 := (phi_le le_rfl hR).trans (by norm_num)
    have h2 := add_le_add (sr_le hD (ε := 1 / Samples.P ^ 6) (by positivity)) (sr_le hD (ε := 1 / Samples.Q ^ 2) (by positivity))
    have h3 : (2540 * (4.001 * 2 ^ 128 * (1 / Samples.P ^ 6) + 4.001 * 2 ^ 128 * (1 / Samples.Q ^ 2)) : ℝ) < 2 ^ (-121.3 : ℝ) := by
      rw [show (-121.3 : ℝ) = -(1213 : ℕ) * ((10 : ℕ) : ℝ)⁻¹ by norm_num, Real.rpow_mul zero_le_two,
        Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num), Real.rpow_natCast, Real.rpow_neg zero_le_two,
        Real.rpow_natCast]
      norm_num [Samples.P, Samples.Q]
    refine (mul_le_mul h1 h2 (by unfold sr; positivity) (by norm_num)).trans_lt ?_
    rw [← mul_add, mul_left_comm]
    exact mul_lt_mul_of_pos_left h3 (by linarith)

end Glaze.Families

end
