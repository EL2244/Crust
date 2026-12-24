import Moulin.Proof.Games.Eng.Num
open Common.Gauss

noncomputable section
namespace Shared.Games.Engine
open Classical Finset Real
open scoped ENNReal

theorem laws : Laws := by
  obtain ⟨c1, c2, c3⟩ := constants
  refine ⟨(draw_near _ _ _ (by norm_num)).mono c2, fun i last hi hl => ?_⟩
  have h1 := zero_le_one.trans (draw_near 13.2 155 16 (by norm_num)).one_le
  have h2 := zero_le_one.trans (one_le_J (13.2 / 6.8542))
  exact (values _ _ _ _ _ (by norm_num) hi hl).mono (by gcongr)

theorem theta_ge {s : ℝ} (hs : 0 < s) : s * √(2 * π) * (1 + 2 * exp (-2 * π ^ 2 * s ^ 2)) ≤ theta s 0 := by
  have hp := pi_pos
  have h := Real.tsum_exp_neg_mul_int_sq (a := 2 * π * s ^ 2) (by positivity)
  have e1 : (2 * π * s ^ 2) ^ (1 / 2 : ℝ) = s * √(2 * π) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]; ring
  have e2 : ∑' j : ℤ, exp (-π / (2 * π * s ^ 2) * (j : ℝ) ^ 2) = theta s 0 :=
    tsum_congr fun j => by unfold rho; congr 1; field_simp; ring
  have hsum : Summable fun j : ℤ => exp (-π * (2 * π * s ^ 2) * (j : ℝ) ^ 2) :=
    (summable_rho (s := 1 / (2 * π * s)) (by positivity) 0).congr fun j => by unfold rho; congr 1; field_simp; ring
  have h3 := hsum.sum_le_tsum {-1, 0, 1} fun j _ => (exp_pos _).le
  rw [h, e1, e2, sum_insert (by decide), sum_pair (by decide), one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h3
  refine le_trans (le_of_eq ?_) h3
  rw [show -2 * π ^ 2 * s ^ 2 = -π * (2 * π * s ^ 2) by ring]
  simp; ring

theorem rpow_le {e : ℝ} (he : 104 ≤ e) : (2 : ℝ) ^ (-e) ≤ 1 / 2 ^ 104 := by
  calc (2 : ℝ) ^ (-e) ≤ 2 ^ (-(104 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by rw [Real.rpow_neg (by norm_num), one_div]; norm_num

end Shared.Games.Engine
