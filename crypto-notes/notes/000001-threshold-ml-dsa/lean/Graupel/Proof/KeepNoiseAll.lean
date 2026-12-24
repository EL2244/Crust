import Common.Tools.GaussTheta
import Common.Tools.Prog
import Graupel.Proof.BindFrame
import Graupel.Proof.BindSlot
import Graupel.Proof.KeepNoiseSpec
import Graupel.Proof.RangeWitBase
import Graupel.Proof.ZeroTail
import Quantum.Proof.BaseForm
import Quantum.Proof.BaseServe
open Common Common.Gauss
noncomputable section
namespace Graupel.Proof.Keep.Noise
open Classical Finset Real
open Graupel.Reshare.Range (chance chance_eq chance_mono div_le_rpow rpow_lt_div)
open Graupel.Proof.Bind (norm_sq)
open scoped ENNReal

def tilt : ℝ := 1 / (2 * 4.53 ^ 2) - 1 / (2 * 5.65 ^ 2)
theorem tilted : mean (gauss 4.53) (fun z => .ofReal (exp (tilt * (z : ℝ) ^ 2))) ≤ .ofReal (exp 0.221) := by
  have T := theta_pos (s := 4.53) (by norm_num) 0
  have e (z : ℤ) : gauss 4.53 0 z * .ofReal (exp (tilt * (z : ℝ) ^ 2)) = .ofReal (Gauss.rho 5.65 (z - 0) / theta 4.53 0) := by
    rw [gauss_apply (by norm_num), ← ENNReal.ofReal_mul (div_pos (rho_pos ..) T).le, div_mul_eq_mul_div, Gauss.rho, Gauss.rho,
      ← exp_add, tilt]
    congr 3; ring
  rw [mean, tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun z => (div_pos (rho_pos ..) T).le)
    ((summable_rho (by norm_num) 0).div_const _), tsum_div_const, ← theta]
  have d : delta 2 ≤ 1 / 10 ^ 6 := delta_two_le.trans ((rpow_le_rpow_of_exponent_le one_le_two
    (show (-112.9 : ℝ) ≤ -(20 : ℕ) by norm_num)).trans (by rw [rpow_neg zero_le_two, rpow_natCast]; norm_num))
  have x : (1.2473 : ℝ) ≤ exp 0.221 :=
    le_trans (by simp [sum_range_succ, Nat.factorial]; norm_num) (sum_le_exp_of_nonneg (by norm_num) 5)
  have up := (theta_mem (s := 5.65) two_pos (by norm_num) 0).2
  have lo := (theta_mem (s := 4.53) two_pos (by norm_num) 0).1
  have r : 0 < √(2 * π) := by positivity
  refine ENNReal.ofReal_le_ofReal (le_trans ((div_le_iff₀ T).2 ?_) x)
  nlinarith [mul_le_mul_of_nonneg_left d r.le]
theorem row_tail : chance law (fun e => 700 < Bind.norm e) ≤ .ofReal (exp (-869.5)) := by
  have t : 0.0087024 ≤ tilt := by rw [tilt]; norm_num
  rw [chance_eq]
  refine (mean_mono _ (g' := fun e => .ofReal (exp (-(tilt * 490000))) * ∏ k, .ofReal (exp (tilt * (e k : ℝ) ^ 2)))
    fun e _ => ?_).trans ?_
  · by_cases c : 700 < Bind.norm e
    swap; · simp [ind, c]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_sum, ← exp_add,
      ← mul_sum, ← norm_sq]
    refine (ind_le_one _).trans (ENNReal.one_le_ofReal.2 (one_le_exp ?_))
    have : 490000 ≤ Bind.norm e ^ 2 := by nlinarith
    nlinarith
  · rw [mean_mul, law, Zero.mean_each_pow 15360 (gauss 4.53) fun z => .ofReal (exp (tilt * (z : ℝ) ^ 2))]
    refine (mul_le_mul_right (pow_le_pow_left' tilted _) _).trans ?_
    rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_nat_mul, ← exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by push_cast; linarith))
end Graupel.Proof.Keep.Noise
