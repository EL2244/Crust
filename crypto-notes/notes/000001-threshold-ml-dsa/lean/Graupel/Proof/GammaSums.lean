import Common.Laws
import Common.Tools.GaussTheta
import Graupel.Statement.Plain
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Common Common.Gauss
noncomputable section
namespace Graupel.Proof.Gamma
open Classical Real
open scoped ENNReal
variable {s u T : ℝ}

theorem delta_one : delta 1 ≤ 1 / 2 ^ 27 := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  have h3 : delta 1 ≤ (2 : ℝ) ^ (-(27 : ℝ)) := by apply delta_le_rpow (by norm_num) <;> nlinarith
  refine h3.trans_eq ?_
  rw [Real.rpow_neg zero_le_two, one_div, ← Real.rpow_natCast]; norm_num
theorem theta_le (hs : 1 ≤ s) (u : ℝ) : theta s u ≤ s * √(2 * π) * (1 + 1 / 2 ^ 27) :=
  (theta_mem one_pos hs u).2.trans (mul_le_mul_of_nonneg_left (by linarith [delta_one]) (by positivity))
theorem theta_ge (hs : 1 ≤ s) (u : ℝ) : s * √(2 * π) * (1 - 1 / 2 ^ 27) ≤ theta s u :=
  le_trans (mul_le_mul_of_nonneg_left (by linarith [delta_one]) (by positivity)) (theta_mem one_pos hs u).1

def kept (s u T : ℝ) (x : ℤ) : ℝ := if |x - u| ≤ T then rho s (x - u) else 0
def inner (s u T : ℝ) : ℝ := ∑' x, kept s u T x
theorem kept_nonneg (x : ℤ) : 0 ≤ kept s u T x := by unfold kept; split_ifs; exacts [(rho_pos ..).le, le_rfl]
theorem summable_kept (hs : 0 < s) : Summable (kept s u T) :=
  .of_nonneg_of_le kept_nonneg (fun x => by unfold kept; split_ifs; exacts [le_rfl, (rho_pos ..).le]) (summable_rho hs u)
theorem tsum_kept (hs : 0 < s) : ∑' x, ENNReal.ofReal (kept s u T x) = .ofReal (inner s u T) :=
  (ENNReal.ofReal_tsum_of_nonneg kept_nonneg (summable_kept hs)).symm
theorem tsum_rho (hs : 0 < s) (u : ℝ) : ∑' x : ℤ, ENNReal.ofReal (rho s (x - u)) = .ofReal (theta s u) := tsum_weights hs.ne' u
theorem exp_small : exp (-24) ≤ 1 / 2 ^ 34 := by
  have : (2 : ℝ) ^ 34 ≤ exp 24 := by
    rw [show (24 : ℝ) = (24 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (a := 2.7) (by norm_num) (by linarith [exp_one_gt_d9]) 24)
  rw [exp_neg, one_div]; exact inv_anti₀ (by positivity) this
theorem inner_ge (hs : 1 ≤ s) (hT : 8 * s ≤ T) (u : ℝ) : s * √(2 * π) * (1 - 1 / 2 ^ 26) ≤ inner s u T := by
  have s0 : 0 < s := by linarith
  have s2 : 0 < 2 * s := by linarith
  have term (x : ℤ) : rho s (x - u) ≤ kept s u T x + 1 / 2 ^ 34 * rho (2 * s) (x - u) := by
    unfold kept; split_ifs with h
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (rho_pos ..).le)
    · have far : (8 * s) ^ 2 ≤ ((x : ℝ) - u) ^ 2 := sq_abs ((x : ℝ) - u) ▸ pow_le_pow_left₀ (by positivity) (by linarith) 2
      refine le_trans ?_ ((mul_le_mul_of_nonneg_right exp_small (rho_pos ..).le).trans_eq (zero_add _).symm)
      rw [rho, rho, ← exp_add, exp_le_exp, show -24 + -((x : ℝ) - u) ^ 2 / (2 * (2 * s) ^ 2) =
        -((x : ℝ) - u) ^ 2 / (2 * s ^ 2) + 3 * ((x - u) ^ 2 - (8 * s) ^ 2) / (8 * s ^ 2) by field_simp; ring]
      exact le_add_of_nonneg_right (div_nonneg (by linarith) (by positivity))
  have sum := (summable_rho s0 u).tsum_le_tsum term ((summable_kept s0).add ((summable_rho s2 u).mul_left _))
  rw [(summable_kept s0).tsum_add ((summable_rho s2 u).mul_left _), tsum_mul_left] at sum
  have lo := theta_ge hs u
  have hi := theta_le (s := 2 * s) (by linarith) u
  have p : 0 ≤ s * √(2 * π) := by positivity
  change theta s u ≤ inner s u T + 1 / 2 ^ 34 * theta (2 * s) u at sum
  rw [mul_assoc 2 s] at hi
  linarith
theorem inner_pos (hs : 1 ≤ s) (hT : 8 * s ≤ T) (u : ℝ) : 0 < inner s u T :=
  lt_of_lt_of_le (mul_pos (by positivity) (by norm_num)) (inner_ge hs hT u)

theorem cut_apply (a : ℝ) (z : ℤ) : noisyRound a z = .ofReal (kept 2 a 27 z / inner 2 a 27) := by
  have t := theta_pos two_pos a
  have i := inner_pos (s := 2) (T := 27) (by norm_num) (by norm_num) a
  have e (x : ℤ) : {z : ℤ | |z - a| ≤ 27}.indicator (gauss 2 a) x = .ofReal (kept 2 a 27 x) * .ofReal (theta 2 a)⁻¹ := by
    by_cases h : |x - a| ≤ 27
    · rw [Set.indicator_of_mem (show x ∈ {z : ℤ | |z - a| ≤ 27} from h), kept, if_pos h, gauss_apply two_ne_zero,
        div_eq_mul_inv, ENNReal.ofReal_mul (rho_pos ..).le]
    · rw [Set.indicator_of_notMem (show x ∉ {z : ℤ | |z - a| ≤ 27} from h), kept, if_neg h]; simp
  have some : ∃ x ∈ {z : ℤ | |z - a| ≤ 27}, x ∈ (gauss 2 a).support := ⟨round a,
    (abs_sub_comm _ _).trans_le ((abs_sub_round a).trans (by norm_num)), by
      rw [PMF.mem_support_iff, gauss_apply two_ne_zero, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact div_pos (rho_pos ..) t⟩
  rw [noisyRound, given, dif_pos some, PMF.filter_apply]
  simp only [e]
  rw [ENNReal.tsum_mul_right, tsum_kept two_pos, ← ENNReal.ofReal_mul (kept_nonneg _), ← ENNReal.ofReal_mul i.le,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (kept_nonneg _) (by positivity))]
  congr 1; field_simp
end Graupel.Proof.Gamma
