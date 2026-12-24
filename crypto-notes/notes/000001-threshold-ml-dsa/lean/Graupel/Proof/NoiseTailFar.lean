import Graupel.Proof.BindSlot
import Graupel.Proof.GPlanMain
import Graupel.Proof.Games.Wit.A
import Graupel.Proof.NoiseTailSpec
import Graupel.Proof.RangeWitBase
import Graupel.Proof.SignCoreFlag
import Graupel.Proof.SignWitLaw
open Common Common.Gauss
noncomputable section
namespace Graupel.Proof.Noise.Tail
open Classical Finset Real Graupel.Proof.Rows
open Graupel.Proof.Games
open Graupel.Reshare.Range (chance chance_eq)
open scoped ENNReal

theorem mean_parts (p : PMF ℤ) (g : Fin 4 → Fin 15360 → ℤ → ℝ≥0∞) :
    mean (partsOf p) (fun v => ∏ a, ∏ k, g a k (v a k)) = ∏ a, ∏ k, mean p (g a k) := by
  rw [partsOf, Wit.each_prod 4 _ fun a (y : Coefficients) => ∏ k, g a k (y k)]
  exact prod_congr rfl fun a _ => Wit.each_prod _ _ (g a)
theorem size_square (v : Parts) : Rows.size v ^ 2 = ∑ a, ∑ k, (v a k : ℝ) ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
theorem doubled {s : ℝ} (hs : 2 ≤ s) :
    mean (gauss s) (fun z => .ofReal (exp (3 / (8 * s ^ 2) * (z : ℝ) ^ 2))) ≤ .ofReal (exp 1) := by
  have pos : 0 < s := by linarith
  have T := theta_pos pos 0
  have e (z : ℤ) : gauss s 0 z * .ofReal (exp (3 / (8 * s ^ 2) * (z : ℝ) ^ 2)) =
      .ofReal (Gauss.rho (2 * s) (z - 0) / theta s 0) := by
    rw [gauss_apply pos.ne', ← ENNReal.ofReal_mul (div_pos (rho_pos ..) T).le, div_mul_eq_mul_div, Gauss.rho, Gauss.rho,
      ← exp_add]
    congr 3; field_simp; ring
  rw [mean, tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun z => (div_pos (rho_pos ..) T).le)
    ((summable_rho (by positivity) 0).div_const _), tsum_div_const, ← theta]
  have d : delta 2 ≤ 1 / 10 ^ 6 := delta_two_le.trans ((rpow_le_rpow_of_exponent_le one_le_two
    (show (-112.9 : ℝ) ≤ -(20 : ℕ) by norm_num)).trans (by rw [rpow_neg zero_le_two, rpow_natCast]; norm_num))
  have up := (theta_mem (s := 2 * s) two_pos (by linarith) 0).2
  have lo := (theta_mem two_pos hs 0).1
  have r : 0 < s * √(2 * π) := by positivity
  refine ENNReal.ofReal_le_ofReal (le_trans ((div_le_iff₀ T).2 ?_) exp_one_gt_d9.le)
  nlinarith [mul_le_mul_of_nonneg_left d r.le]
theorem norm_tail {s B : ℝ} (hs : 2 ≤ s) (hB : 500 * s ≤ B) :
    Reshare.Range.chance (partsOf (gauss s)) (B < Rows.size ·) ≤ .ofReal (2 ^ (-1000 : ℝ)) := by
  have pos : 0 < s := by linarith
  rw [chance_eq]
  refine (mean_mono _ (g' := fun v => .ofReal (exp (-93750)) * ∏ a, ∏ k, .ofReal (exp (3 / (8 * s ^ 2) * (v a k : ℝ) ^ 2)))
    fun v _ => ?_).trans ?_
  · by_cases c : B < Rows.size v
    swap; · simp [ind, c]
    simp only [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← mul_sum]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← size_square]
    refine (ind_le_one _).trans (ENNReal.one_le_ofReal.2 (one_le_exp ?_))
    have : (500 * s) ^ 2 ≤ Rows.size v ^ 2 := pow_le_pow_left₀ (by positivity) (hB.trans c.le) 2
    rw [neg_add_eq_sub, sub_nonneg, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  · rw [mean_mul, mean_parts (gauss s) fun _ _ z => .ofReal (exp (3 / (8 * s ^ 2) * (z : ℝ) ^ 2))]
    refine (mul_le_mul_right (prod_le_prod' fun _ _ => prod_le_prod' fun _ _ => doubled hs) _).trans ?_
    simp only [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, sum_const, card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, rpow_def_of_pos two_pos]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    simp only [nsmul_eq_mul]; push_cast; linarith [log_two_lt_d9]
theorem far : Far := ⟨norm_tail (by norm_num) (by norm_num), norm_tail (by norm_num) (by norm_num [prf])⟩

theorem short : Short := fun s m => by
  have key := (Sign.Wit.given_mem Sign.some_pass s).1 m
  have range := Sign.mem_stockKey.1 key.2
  refine ⟨⟨fun i => (range.1 i).trans (by norm_num), fun i => (range.2 i).trans (by norm_num)⟩, fun γ hγ c hc => ?_⟩
  · have w (i) : |(autocorrelation c i : ℝ)| ≤ 12 := by
      by_cases e : i = 0
      · norm_num [autocorrelation, e]
      · exact_mod_cast hc.2.2.1 i e
    have off := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (w i) (Plan.cut_meets (Plan.each_meets hγ i)) (abs_nonneg _) (by norm_num)))
    simp only [mul_sub, sum_sub_distrib, Plan.energy_centre hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at off
    have top := Plan.energy_le hc key.1
    have low : (0 : ℝ) ≤ Plan.energy c s := by unfold Plan.energy; positivity
    have bar : 0 ≤ gammaFactor ∧ gammaFactor ≤ 4.24 := by norm_num [gammaFactor, q]
    have cap := Reshare.Range.nat_le_rpow 118300000 269 10 (e := 26.9) (by norm_num) (by norm_num) (by decide +kernel)
    push_cast at off cap ⊢
    rw [abs_le] at off ⊢
    constructor <;> nlinarith [mul_le_mul bar.2 top low (by norm_num), mul_nonneg bar.1 low]
end Graupel.Proof.Noise.Tail
