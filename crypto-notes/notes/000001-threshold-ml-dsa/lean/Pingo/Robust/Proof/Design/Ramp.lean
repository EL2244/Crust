import Pingo.Robust.Proof.Design.Numbers
import Pingo.Game.Ramp.Rows
import Pingo.Game.Ramp.Continuous
import Pingo.Scores.Twist.Main
import Pingo.Rate.Proof.Union

/-! # The end on a ramp -/
noncomputable section
namespace Pingo.Robust.Proof.Design.Numbers
open Finset Real Common Coin JointTest

theorem factor_le : ∀ ρ ∈ rows, Rate.factor ρ ≤ 1.07 := fun ρ h => by
  have a : ∀ ρ ∈ rows, (Rate.factors.lookup (ρ.N, ρ.active)).getD 0 ≤ 1070 := by decide
  have b := (Nat.cast_le (α := ℝ)).2 (a ρ h)
  rw [Rate.factor, div_le_iff₀ (by norm_num)]
  exact b.trans (by norm_num)

theorem room : (2 : ℝ) ^ (0.302 : ℝ) * (1.07 * (1 + 2⁻¹ ^ 14)) ≤ 2 ^ (0.4 : ℝ) := by
  rw [show (0.4 : ℝ) = 0.302 + 0.098 by norm_num, rpow_add two_pos]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [rpow_def_of_pos two_pos]
  have a : (0.0679284 : ℝ) ≤ log 2 * 0.098 := by linarith [log_two_gt_d9]
  refine le_trans ?_ ((quadratic_le_exp_of_nonneg (by norm_num)).trans (exp_le_exp.2 a))
  norm_num

/-- The last step: the rate and the factor of the embedding enter the power of two. -/
theorem finish {x y η R : ℝ} (R0 : 0 ≤ R) (hR : R ≤ 1.07) (η1 : 1 ≤ η) (hη : η ≤ 1 + 2⁻¹ ^ 14)
    (h : x ≤ 2 ^ (-94.8 : ℝ) - 1 / 2 ^ 150 + 2 ^ (0.302 : ℝ) * R * (η * y + 1 / 2 ^ 152)) :
    x ≤ 2 ^ (-94.8 : ℝ) + 2 ^ (0.4 : ℝ) * max y (1 / 2 ^ 192) := by
  have y0 : 0 ≤ max y (1 / 2 ^ 192) := le_max_of_le_right (by positivity)
  have a : η * y ≤ (1 + 2⁻¹ ^ 14) * max y (1 / 2 ^ 192) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)).trans (mul_le_mul_of_nonneg_right hη y0)
  have b : (2 : ℝ) ^ (0.302 : ℝ) ≤ 2 := (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (rpow_one 2)
  have c := mul_le_mul b hR R0 zero_le_two
  have d : (2 : ℝ) ^ (0.302 : ℝ) * R * (η * y) ≤ 2 ^ (0.4 : ℝ) * max y (1 / 2 ^ 192) := by
    refine (mul_le_mul_of_nonneg_left a (by positivity)).trans (le_trans ?_ (mul_le_mul_of_nonneg_right room y0))
    rw [← mul_assoc, ← mul_assoc]
    gcongr
  rw [mul_add] at h
  linarith

theorem onRamp : OnRamp := by
  intro _ ρ h C U some N q m k n hr hC hU cap K shape deal Γ A calls B x st
  obtain ⟨row, ramp, -⟩ := rowsHold.2 _ hr
  have keeps := (Game.Ramp.rampRows.1 ρ row ramp).2.2.1
  have keep := keeps (7.2, 1.475) (by norm_num) le_rfl (by norm_num) le_rfl
  have rate := (Rate.ramp_rate ρ row ramp).1
  set p := ((K.deal ρ shape).toOuterMeasure {d | AllPass ρ d}).toReal
  have p0 : 0 < p := ENNReal.toReal_nonneg.lt_of_ne fun e : 0 = p => by rw [← e, zero_mul] at rate; linarith
  have hR : p⁻¹ ≤ 1.07 := le_trans (by rwa [inv_le_iff_one_le_mul₀' p0]) (factor_le ρ hr)
  have e : ((K.deal ρ shape).map fun d => (K.seen U d.1, d.2)).map (·.1) = (K.deal ρ shape).map fun d => K.seen U d.1 :=
    PMF.map_comp _ _ _
  have core {y : ℝ} (key : keyOnly ((K.deal ρ shape).map fun d => (K.seen U d.1, d.2)) B ≤ y) :
      x ≤ 2 ^ (-94.8 : ℝ) - 1 / 2 ^ 150 + 2 ^ (0.302 : ℝ) * p⁻¹ * (y + 1 / 2 ^ 152) :=
    sharp (Γ := Γ) (deal := K.deal ρ shape) (A := A) hr ((card_le_card hC).trans hU.le) Scores.printedHolds.2.2
      (fun d hd pass => by
        obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
        exact Game.Ramp.fits shape s row keep hC pass)
      (mul_inv_cancel₀ p0.ne') cap calls key
  refine ⟨finish (inv_pos.2 p0).le hR (η := 1 + 2⁻¹ ^ 200) (le_add_of_nonneg_right (by positivity)) (by norm_num) (core ?_),
    fun a a1 a2 a3 a4 => finish (inv_pos.2 p0).le hR (le_add_of_nonneg_right (by positivity)) le_rfl (core ?_)⟩
  · have k := (((Game.Ramp.rampKey ρ h Scores.printed K shape C _ row keep).2 U hC hU).2 B).1
    rwa [e] at k
  · have k := (Game.Ramp.rampKeyContinuous ρ K shape U a row (keeps a a1 a2 a3 a4) hU B).1
    rwa [e] at k

end Pingo.Robust.Proof.Design.Numbers

namespace Pingo.Robust.Proof.Design
theorem onRamp : OnRamp := Numbers.onRamp
end Pingo.Robust.Proof.Design
