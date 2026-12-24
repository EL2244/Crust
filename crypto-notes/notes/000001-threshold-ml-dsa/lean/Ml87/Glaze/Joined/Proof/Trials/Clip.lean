import Ml87.Glaze.Joined.Proof.Tools
import Ml87.Glaze.Common.Tools.Subgaussian
import Ml87.Glaze.Joined.Proof.Trials.Passing
-- A copy of `Glaze.Joined.Proof.Trials.Clip` at the constants of ML-DSA-87.
/-! # The clip of a trial -/
noncomputable section
namespace Glaze.Game.Joined.Trials
open Common hiding Vec
open Common.Gauss Classical Matrix Real
open Finset hiding image
open scoped ENNReal

/-- The ratio `D_σ(z)/(6.5 D_σ(y))`. -/
def ratio (y z : Fin 70 → ℤ) : ℝ := exp ((∑ j, (y j : ℝ) ^ 2 - ∑ j, (z j : ℝ) ^ 2) / (2 * 7873920 ^ 2)) / 6.5
theorem ratio_pos (y z : Fin 70 → ℤ) : 0 < ratio y z := by unfold ratio; positivity
theorem keeps_true (y z : Fin 70 → ℤ) : keeps y z true = .ofReal (min 1 (ratio y z)) * ind (Within z) := by
  rw [← mean_ind_eq, keeps, mean_map, mean_bind', mean_biased, min_eq_left (ENNReal.ofReal_le_one.2 (min_le_left _ _))]
  simp [ratio, ind_neg]
theorem mean_bool (p : PMF Bool) (φ : Bool → ℝ≥0∞) : mean p φ = p true * φ true + p false * φ false := by simp [mean, tsum_fintype]
/-- The ratio turns the law of `y + v` into the law of the mask. -/
theorem mean_ratio (v : Fin 70 → ℤ) (ψ : (Fin 70 → ℤ) → ℝ≥0∞) :
    mean testMask (fun y => .ofReal (ratio y (y + v)) * ψ (y + v)) = .ofReal (1 / 6.5) * mean testMask ψ := by
  rw [mean, mean, ← ENNReal.tsum_mul_left, ← (Equiv.addRight v).tsum_eq fun z => _ * (testMask z * ψ z)]
  refine tsum_congr fun y => ?_
  have t : 0 < ∏ _i : Fin 70, theta 7873920 0 := prod_pos fun _ _ => theta_pos (by norm_num) 0
  rw [Equiv.coe_addRight, ← mul_assoc, ← mul_assoc, testMask, each_gauss_apply fun _ => mask_ne, each_gauss_apply fun _ => mask_ne,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ratio, div_mul_div_comm, ← exp_add, div_mul_div_comm, one_mul, mul_comm 6.5]
  congr 4
  simp only [sub_zero, ← sum_div]; ring
/-- A kept value has at most its ideal mass. -/
theorem kept_le (v : Fin 70 → ℤ) (ψ : (Fin 70 → ℤ) → ℝ≥0∞) :
    mean testMask (fun y => keeps y (y + v) true * ψ (y + v)) ≤ .ofReal (1 / 6.5) * mean testMask fun z => ind (Within z) * ψ z := by
  rw [← mean_ratio v]
  refine mean_mono _ fun y _ => ?_
  rw [keeps_true, mul_assoc]; gcongr; exact min_le_right _ _
/-- Bernoulli's inequality at the point `45/44`. -/
theorem le_min_add {t : ℝ} (h : 0 ≤ t) : t ≤ min 1 t + 44 ^ 44 / 45 ^ 45 * t ^ 45 := by
  rcases le_total 1 t with c | c
  · have := one_add_mul_le_pow (a := 44 / 45 * t - 1) (by linarith) 45
    rw [add_sub_cancel, mul_pow] at this
    rw [min_eq_left c]; norm_num at this ⊢; linarith
  · rw [min_eq_right c]; exact le_add_of_nonneg_right (by positivity)
theorem mean_ratio_pow (v : Fin 70 → ℤ) : mean testMask (fun y => .ofReal (ratio y (y + v) ^ 45)) ≤
    .ofReal (1 / 6.5 ^ 45) * ∏ j, .ofReal (exp (1980 / 7873920 ^ 2 * (v j : ℝ) ^ 2 / 2)) := by
  have e (y : Fin 70 → ℤ) : ratio y (y + v) ^ 45 = 1 / 6.5 ^ 45 * exp (-45 / (2 * 7873920 ^ 2) * ∑ j, (v j : ℝ) ^ 2) *
      exp (-45 / 7873920 ^ 2 * ∑ j, (v j : ℝ) * y j) := by
    have : ∑ j, (((y + v) j : ℤ) : ℝ) ^ 2 = ∑ j, (y j : ℝ) ^ 2 + 2 * ∑ j, (v j : ℝ) * y j + ∑ j, (v j : ℝ) ^ 2 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by simp only [Pi.add_apply]; push_cast; ring
    rw [ratio, this, div_pow, ← exp_nat_mul, mul_assoc, ← exp_add, one_div, inv_mul_eq_div]
    congr 2; push_cast; ring
  simp only [e]
  rw [mean_congr _ fun y _ => ENNReal.ofReal_mul (by positivity), mean_mul, ← Subgaussian.ofReal_exp_sum, ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine mul_le_mul_right ((mul_le_mul_right (mgf_linear (fun _ => mask_ne) _ _) _).trans_eq ?_) _
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← sum_mul, ← sum_div, ← mul_sum]
  congr 2; ring
/-- One entry of `G a` under Gaussian entries. -/
theorem mean_row (a : Fin 257 → ℤ) (h : ∑ t, a t ^ 2 ≤ 4101 ^ 2) :
    mean (each 257 fun _ => gauss 32) (fun g => .ofReal (exp (1980 / 7873920 ^ 2 * ((g ⬝ᵥ a : ℤ) : ℝ) ^ 2 / 2))) ≤ .ofReal (√0.45)⁻¹ := by
  have h' : ∑ t, (a t : ℝ) ^ 2 ≤ 4101 ^ 2 := by exact_mod_cast h
  have p : Subgaussian.Proxy (each 257 fun _ => gauss 32) (fun g (_ : Unit) => ∑ t, (a t : ℝ) * g t) ((32 * 4101) ^ 2) := fun l => by
    simp only [Fintype.sum_unique]
    refine (mgf_linear (fun _ => by norm_num) _ _).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
    rw [← sum_mul]; nlinarith [mul_le_mul_of_nonneg_left h' (sq_nonneg (l default))]
  have := p.quad (κ := Unit) (e := fun _ _ => 1) (by simp) (μ := fun _ => 1980 / 7873920 ^ 2) (fun _ => by positivity) fun _ => by norm_num
  simp only [Fintype.sum_unique, Fintype.prod_unique, one_mul] at this
  rw [show (1 - (32 * 4101) ^ 2 * (1980 / 7873920 ^ 2) : ℝ) = 0.45 by norm_num] at this
  simpa only [dotProduct, Int.cast_sum, Int.cast_mul, mul_comm (a _ : ℝ)] using this
/-- The clip. -/
theorem clip_le (a : Fin 257 → ℤ) (h : ∑ t, a t ^ 2 ≤ 4101 ^ 2) :
    mean testMatrix (fun G => mean testMask fun y => .ofReal (44 ^ 44 / 45 ^ 45 * ratio y (y + G *ᵥ a) ^ 45)) ≤ .ofReal (2⁻¹ ^ 85 / 6.5) := by
  have e : exp (0.0022 : ℝ) ≤ 1.01 := (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  calc _ ≤ mean testMatrix fun G => .ofReal (44 ^ 44 / 45 ^ 45) * (.ofReal (1 / 6.5 ^ 45) * ∏ j, .ofReal (exp (1980 / 7873920 ^ 2 * ((G j ⬝ᵥ a : ℤ) : ℝ) ^ 2 / 2))) :=
        mean_mono _ fun G _ => by
          rw [mean_congr _ fun y _ => ENNReal.ofReal_mul (by positivity), mean_mul]
          exact mul_le_mul_right (mean_ratio_pow _) _
    _ ≤ .ofReal (44 ^ 44 / 45 ^ 45) * (.ofReal (1 / 6.5 ^ 45) * (.ofReal 1.01 * ∏ _j : Fin 70, .ofReal (√0.45)⁻¹)) := by
        rw [mean_mul, mean_mul]
        refine mul_le_mul_right (mul_le_mul_right ((matrix_le.mean_le _).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal e) ?_)) _) _
        exact (mean_each_prod _ fun _ (g : Fin 257 → ℤ) => .ofReal (exp (1980 / 7873920 ^ 2 * ((g ⬝ᵥ a : ℤ) : ℝ) ^ 2 / 2))).trans_le (prod_le_prod' fun _ _ => mean_row a h)
    _ ≤ _ := by
        rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity), show 70 = 2 * 35 from rfl, pow_mul, inv_pow, sq_sqrt (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
/-- The chance to keep a trial falls short of the ideal one by at most the clip. -/
theorem le_kept (a : Fin 257 → ℤ) (h : ∑ t, a t ^ 2 ≤ 4101 ^ 2) :
    .ofReal (passing / 6.5) ≤ mean testMatrix (fun G => mean testMask fun y => keeps y (y + G *ᵥ a) true) + .ofReal (2⁻¹ ^ 85 / 6.5) := by
  refine le_trans ?_ (add_le_add_right (clip_le a h) _)
  rw [← mean_add]
  refine le_mean _ fun G _ => ?_
  rw [← mean_add, div_eq_mul_one_div, mul_comm, ENNReal.ofReal_mul (by norm_num), passing_eq, ← mean_ratio (G *ᵥ a)]
  refine mean_mono _ fun y _ => ?_
  have r := (ratio_pos y (y + G *ᵥ a)).le
  rw [keeps_true]
  refine (mul_le_mul_left ((ENNReal.ofReal_le_ofReal (le_min_add r)).trans ENNReal.ofReal_add_le) _).trans ?_
  rw [add_mul]; exact add_le_add_right (mul_le_of_le_one_right' (ind_le_one _)) _

end Glaze.Game.Joined.Trials
