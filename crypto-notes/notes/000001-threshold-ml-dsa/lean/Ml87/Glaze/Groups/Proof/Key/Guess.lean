import Ml87.Glaze.Groups.Proof.Key.Hides
import Ml87.Glaze.Groups.Proof.Key.Splits
import Ml87.Glaze.Groups.Proof.Key.Clash
import Ml87.Glaze.Common.Tools.Renyi
/-! # A guess of the public key -/
noncomputable section
namespace Glaze.Game.Joined.Groups
open Common Real
open scoped ENNReal

theorem guess_exact (hides : Hides) {ρ : Row} (row : ρ ∈ keys) (U : PieceSet ρ) (g : Mat → Deal ρ → Common.Vec 8 (Fin 1024)) :
    mean (deal ρ) (fun d => mean (Common.unif Mat) fun A => ind (high (image A d.secret) = g A (seen U d))) ≤ 2⁻¹ ^ 568 := by
  have c := keys_class row
  obtain ⟨wide, p₁, p₂, law, near⟩ := hides ρ c U
  have w : (0.7 : ℚ) ≤ ρ.width.1 := by obtain ⟨L, hL, rfl⟩ := List.mem_map.1 row; exact (classes L hL).2.2.2.2.2.1
  have s : 0.7 ≤ √(pooled U ρ.width.1 0) := by
    have w' : (0.7 : ℝ) ≤ ρ.width.1 := le_of_eq_of_le (by norm_num) ((Rat.cast_le (K := ℝ)).2 w)
    exact le_sqrt_of_sq_le ((pow_le_pow_left₀ (by norm_num) w' 2).trans ((wide _ (by simp)).1.trans (wide _ (by simp)).2))
  have mass (o k c') : mean (p₁ o k) (fun a => ind ((a : Fq) = c')) ≤ .ofReal 0.6 := by
    refine (((near o).1 k).1.mean_le _).trans ((mul_le_mul_right (Clash.residue s _ _) _).trans ?_)
    have m : (ρ.m : ℝ) ≤ 9 := by exact_mod_cast c.sizes.2.2.2.2.2
    have e : (ρ.m - 1) * iota ≤ 0.01 := (mul_le_mul (by linarith : _ ≤ (8 : ℝ)) iota_mem.2 iota_mem.1 (by norm_num)).trans (by norm_num)
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [exp_le_exp.2 e, exp_bound_div_one_sub_of_interval (x := 0.01) (by norm_num) (by norm_num)])
  have := congrArg (mean · fun x => mean (Common.unif Mat) fun A => ind (high (image A (x.2 + x.1.secret)) = g A x.1)) law
  simp only [mean_map, mean_bind', mean_pure', ← secret_split] at this
  rw [this]
  refine mean_le _ fun d _ => (mean_comm ..).trans_le ((Clash.guessed _ (mass _) _ _ _ (e := 2⁻¹ ^ 569) (by simp) (by simp)).trans ?_)
  have small : (ENNReal.ofReal 0.6 ^ 7 + (1 / 4) ^ 8 : ℝ≥0∞) ≤ 2⁻¹ ^ 5 := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have half : (2⁻¹ ^ 569 : ℝ≥0∞) + 2⁻¹ ^ 569 = 2⁻¹ ^ 568 := by rw [← two_mul, pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [← half]
  refine add_le_add_right (ENNReal.inv_mul_le_iff (by simp) (by simp) |>.2 ((pow_le_pow_left' small _).trans ?_)) _
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right_of_le_one' (by simp) (by norm_num)
theorem guess_of (hides : Hides) : Guess := by
  refine ⟨fun σ h u x => le_trans ((mean_ind_eq ..).symm.trans_le (mean_ind_mono _ fun a _ e => by rw [e])) (Clash.residue h u x), fun ρ row U g => ?_⟩
  have e (δ : PMF (Deal ρ)) : mean (Common.unif Mat) (fun A => δ.toOuterMeasure {d | high (image A d.secret) = g A (seen U d)}) =
      mean δ fun d => mean (Common.unif Mat) fun A => ind (high (image A d.secret) = g A (seen U d)) := by simp only [← mean_ind]; exact mean_comm ..
  have exact := guess_exact hides row U g
  refine ⟨(e _).trans_le exact, fun δ near => (e _).trans_le ?_⟩
  refine (mean_le_renyi (by norm_num) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top near) fun _ => mean_ind_le_one ..).trans
    ((mul_le_mul' (ENNReal.rpow_le_rpow near (by norm_num)) (ENNReal.rpow_le_rpow exact (by norm_num))).trans ?_)
  have d : (2 : ℝ) ^ (-50 : ℝ) ≤ 2 ^ (-1 : ℝ) := rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have d0 : (0 : ℝ) < 2 ^ (-50 : ℝ) := by positivity
  have two (n : ℕ) : (2⁻¹ ^ n : ℝ≥0∞) = .ofReal (exp (-n * log 2)) := by
    rw [neg_mul, ← mul_neg, exp_nat_mul, exp_neg, exp_log two_pos, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [two, two, ENNReal.ofReal_rpow_of_pos (exp_pos _), ENNReal.ofReal_rpow_of_pos (exp_pos _), ← ENNReal.ofReal_mul (by positivity), ← exp_mul, ← exp_mul, ← exp_add]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  rw [rpow_neg_one] at d
  push_cast; nlinarith [log_two_gt_d9]
theorem guess : Guess := guess_of hides

end Glaze.Game.Joined.Groups
