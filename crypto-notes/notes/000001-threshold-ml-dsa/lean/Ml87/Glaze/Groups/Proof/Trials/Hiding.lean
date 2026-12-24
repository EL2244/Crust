import Ml87.Glaze.Groups.Proof.Trials.Clip
-- A copy of `Ml87.Glaze.Joined.Proof.Trials.Hiding` for keys on small groups.
/-! # One trial hides the direction -/
noncomputable section
namespace Glaze.Game.Joined.Trials
open Common hiding Vec
open Common.Gauss Classical Matrix Real
open Finset hiding image
open scoped ENNReal

theorem mean_real (a : Fin 257 → ℤ) (φ : Option (Wide × (Fin 70 → ℤ)) → ℝ≥0∞) : mean (realTrial a) φ = mean testMatrix fun G => mean testMask fun y =>
    keeps y (y + G *ᵥ a) true * φ (some (G, y + G *ᵥ a)) + keeps y (y + G *ᵥ a) false * φ none := by
  rw [mean_comm]
  simp only [realTrial, mean_bind', mean_pure', mean_bool]; rfl
theorem mean_ideal (φ : Option (Wide × (Fin 70 → ℤ)) → ℝ≥0∞) (h : φ none = 0) :
    mean idealTrial φ = mean testMatrix fun G => .ofReal (1 / 6.5) * mean testMask fun z => ind (Within z) * φ (some (G, z)) := by
  simp only [← mean_mul]
  rw [mean_comm]
  simp only [idealTrial, mean_bind', mean_pure', mean_biased, min_eq_left (ENNReal.ofReal_le_one.2 (show (1 / 6.5 : ℝ) ≤ 1 by norm_num))]
  refine mean_congr _ fun z _ => mean_congr _ fun G _ => ?_
  by_cases c : Within z <;> simp [c, h, ind]
theorem oneTrial : OneTrial := fun a h => by
  refine ⟨fun x => ?_, ?_⟩
  · rw [← mean_ind_eq, ← mean_ind_eq, mean_real, mean_ideal _ (ind_neg (by simp))]
    refine mean_mono _ fun G _ => le_trans (mean_mono _ fun y _ => ?_) (kept_le (G *ᵥ a) fun z => ind (some (G, z) = some x))
    rw [ind_neg (p := none = some x) (by simp), mul_zero, add_zero]
  have p0 := passing_ge
  have p1 := passing_le
  have r := mean_ind_add_not (realTrial a) (· = none)
  have i := mean_ind_add_not idealTrial (· = none)
  rw [mean_ind_eq, mean_real] at r
  rw [mean_ind_eq, mean_ideal _ (ind_neg (by simp))] at i
  simp only [reduceCtorEq, not_false_eq_true, not_true_eq_false, ind_pos trivial, ind_neg not_false, mul_one, mul_zero, add_zero, mean_const] at r i
  rw [← passing_eq, ← ENNReal.ofReal_mul (by norm_num), mul_comm, ← div_eq_mul_one_div] at i
  have i' : idealTrial none = .ofReal (1 - passing / 6.5) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]; exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top i
  have k := (r.trans i.symm).le.trans (add_le_add_right (le_kept a h) _)
  rw [add_comm (mean _ _), ← add_assoc, ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top (r ▸ le_add_self))] at k
  refine k.trans_eq ?_
  have : (0 : ℝ) < 6.5 - passing := by linarith
  rw [i', ← ENNReal.ofReal_add (sub_nonneg.2 ((div_le_one (by norm_num)).2 (by linarith))) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp
theorem maskSpread : MaskSpread := ⟨mask_spread, fun v => by
  have := (kept_le v fun _ => 1).trans (mul_le_of_le_one_right' (mean_le_one _ fun z => by simpa using ind_le_one _))
  simpa only [mul_one, mean, PMF.bind_apply] using this⟩

end Glaze.Game.Joined.Trials
