import Ml87.Glaze.Common.Tools.GaussTheta
import Ml87.Glaze.Moulin.Proof.First.Mean.Base
-- A copy of `Moulin.Proof.Engine.KerSq`, cut to what is used here, with no constant changed.
open Common Common.Gauss Moulin.Base
noncomputable section
namespace Moulin.Engine.Ker
open Classical Finset Real
open Common (each gauss)
open scoped ENNReal
variable {α : Type}

theorem mean_lt_le (p : PMF α) (w : α → ℝ) (T : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    mean p (fun a => if w a ≤ T then 0 else 1) ≤ .ofReal (exp (-(t * T))) * mean p fun a => .ofReal (exp (t * w a)) := by
  rw [← mean_mul]
  refine mean_mono p fun a _ => ?_
  split_ifs with h
  · exact zero_le
  · rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_exp (by nlinarith [not_le.1 h]))
theorem theta_zero {s : ℝ} (hs : 0 < s) : theta s 0 = s * √(2 * π) * theta (2 * π * s)⁻¹ 0 := by
  have h := theta_poisson hs 0
  apply Complex.ofReal_injective
  rw [h, Complex.ofReal_mul (s * √(2 * π))]
  congr 1
  unfold theta rho
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_exp]
  congr 1
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hp' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring
theorem theta_mono {a s : ℝ} (ha : 0 < a) (h : a ≤ s) : theta a 0 ≤ theta s 0 :=
  (summable_rho ha 0).tsum_le_tsum (fun j => by
    unfold rho
    rw [neg_div, neg_div]
    gcongr) (summable_rho (ha.trans_le h) 0)
theorem gauss_sq {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (h : 2 * t * s ^ 2 < 1) :
    mean (gauss s 0) (fun x => .ofReal (exp (t * (x : ℝ) ^ 2))) ≤ .ofReal (√(1 - 2 * t * s ^ 2))⁻¹ := by
  set r := √(1 - 2 * t * s ^ 2)
  have hr : 0 < r := sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = 1 - 2 * t * s ^ 2 := sq_sqrt (by linarith)
  have hr1 : r ≤ 1 := by nlinarith [mul_nonneg ht (sq_nonneg s)]
  have hs' : 0 < s / r := div_pos hs hr
  have hθ := theta_pos hs 0
  have e (x : ℤ) : gauss s 0 x * .ofReal (exp (t * (x : ℝ) ^ 2)) = .ofReal (rho (s / r) (x - 0) / theta s 0) := by
    rw [gauss_apply hs.ne', ← ENNReal.ofReal_mul (div_nonneg (rho_pos _ _).le hθ.le), div_mul_eq_mul_div]
    unfold rho
    rw [← exp_add]
    congr 3
    field_simp
    rw [hr2]; ring
  unfold mean
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => div_nonneg (rho_pos _ _).le hθ.le) ((summable_rho hs' 0).div_const _),
    tsum_div_const]
  refine ENNReal.ofReal_le_ofReal ?_
  change theta (s / r) 0 / theta s 0 ≤ _
  have hm : theta (2 * π * (s / r))⁻¹ 0 ≤ theta (2 * π * s)⁻¹ 0 := theta_mono (by positivity) (by
    gcongr; exact le_div_self hs.le hr hr1)
  rw [div_le_iff₀ hθ, theta_zero hs', theta_zero hs]
  calc _ ≤ s / r * √(2 * π) * theta (2 * π * s)⁻¹ 0 := by gcongr
    _ = _ := by ring
end Moulin.Engine.Ker
