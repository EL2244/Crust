import Rime.Estimates.Proof.Figures.Row
import Rime.Estimates.Proof.Guarded.Mass
import Rime.Estimates.Repair.Proof.Guarded.Plan
open Rime.Constants
noncomputable section
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
open Classical Finset Function Real
open Shared.Games Shared.GamesRime
open Rime.Constants (avg chance avg_bind avg_map avg_pure avg_le_avg avg_const_mul)
open Rime.Strict (one chance_avg gauss_beside val_add each_all gauss₂_bind carry strings_le)
open Rime.Estimates.Figs (hi hi_close high_val)
open scoped ENNReal
export Rime.Estimates.Strict (window boxes exact_light)
theorem light {V : ℕ} (hV : 2 ^ 26 ≤ V) (u : Fits (32 * V, 1) (V, 1)) : Light V := fun A h => by
  have m := Figs.nonce_of u
  have e : exp (16383 * vector) ≤ 2 ^ (16384 : ℝ) := by
    have : vector ≤ 2817 / 2 ^ 30 := by
      have a : (2 : ℝ) ^ (-92.43 : ℝ) ≤ 1 / 2 ^ 30 := (rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (-92.43 : ℝ) ≤ -(30 : ℕ))).trans
        (by rw [rpow_neg zero_le_two, rpow_natCast, one_div])
      have b : (2 : ℝ) ^ (-118.1 : ℝ) ≤ 1 / 2 ^ 30 := (rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (-118.1 : ℝ) ≤ -(30 : ℕ))).trans
        (by rw [rpow_neg zero_le_two, rpow_natCast, one_div])
      unfold vector; linarith
    rw [rpow_def_of_pos two_pos]; exact exp_le_exp.2 (by nlinarith [log_two_gt_d9])
  have m' : moment 16384 (sampLaw (32 * V, 1) (V, 1)) (wide 1 V 0) ≤ 2 ^ (16384 : ℝ) := m.trans (by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos]; exact ENNReal.ofReal_le_ofReal e)
  change chance _ _ ≤ _
  rw [chance_avg]
  refine (strings_le _ _ _).trans ((carry (by norm_num : (1 : ℝ) < 16384) _ (wide 1 V 0) _
    (ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofNat_ne_top) m')).trans ?_)
  rw [wide_one] at m' ⊢
  refine (mul_le_mul' (ENNReal.rpow_le_rpow m' (by norm_num)) (ENNReal.rpow_le_rpow (exact_light hV _ A h) (by norm_num))).trans ?_
  rw [ENNReal.rpow_rpow_inv (by norm_num), ← ENNReal.rpow_natCast, ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_mul,
    one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_neg]
  nth_rw 1 [← ENNReal.rpow_one 2]
  rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
  exact ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
theorem mass : Mass := fun ρ h => light (by revert ρ; decide) (Figs.rows_fit ρ h).nonce
end Rime.Estimates.Repair.Strict
