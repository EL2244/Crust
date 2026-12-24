import LateApproval.Proof.Plan
import LateApproval.Proof.Figures

/-! # From the late game to the simulator, for any form -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical MoulinTables
open MoulinCores (bits smoothFactor)
open Join (odds_nonneg)

theorem core_of (early : StepEarly) (small : StepSmall) (tilt : StepTilt) (clip : StepClip) (back : StepBack) (hide : StepHide) (ahead : StepAhead)
    (spare : StepSpare) (arm : StepArm) : StepCore := by
  intro F p N ball key D ok good gb
  have e1 := early F p N ball key.pub (keyed F key.2) (unreleased D)
  have e2 := small F p N ball key.pub (keyed F key.2) ok (unreleased D)
  have e3 := tilt F p N ball key ok good gb (unreleased D)
  have e4 := clip F p N ball key.pub ok (unreleased D)
  have e5 := back F p N ball key.pub (clipTest F) (unreleased D)
  have e6 := hide F p N ball key.pub D good.2.1
  have e7 := ahead (flagged F) p Prod.snd N ball key.pub (coinTest _) (unflagged D)
  have e8 := spare (flagged F) p Prod.snd N ball key.pub good.1 (fun r φ c D h => (if_neg (by simp [h])).le) (unflagged D)
  have e9 := arm F p N ball key.pub D
  have s := MoulinCores.Join.one_le_smoothFactor
  have r0 := rest_pos F.row
  have a := e7.trans (e8.trans (mul_le_mul_of_nonneg_left e9 (by positivity)))
  have b := e4.trans (e5.trans (e6.trans (add_le_add_left (div_le_div_of_nonneg_right a r0.le) _)))
  have c := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (odds_nonneg _ _) b (show (0 : ℝ) ≤ 1 - 1 / 256 by norm_num))
    (Real.exp_pos (N.tries * F.row.loss)).le
  rw [div_eq_mul_one_div _ (1 - most F.row), mul_comm _ (1 / (1 - most F.row))] at c
  simp only [stages, chain, Real.rpow_one, one_mul, add_zero] at *
  linarith

end LateApproval
