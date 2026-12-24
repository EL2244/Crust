import MoulinHelped.Adaptive.Proof.Plan
import MoulinHelped.Adaptive.Static.Proof.Invariants.All
import MoulinHelped.Adaptive.Static.Proof.Packed.SumTop
import MoulinHelped.Adaptive.Static.Proof.Programs.All
/-! # The sum of f + 1 dithers against the ideal signer's dither and a Gaussian, in the game with a buffer -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Function Shared.Games Moulin.Proof Common Round
open scoped ENNReal

theorem sumsHeld : SumsHeld := by
  intro G g A hG
  have c1 : 1 ≤ ENNReal.ofReal (Real.exp (2 ^ (-76.4 : ℝ))) := ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  refine (hop keeps planned passed hG (μ := heldMid g (Aim.unguarded World.ideal)) (μ' := heldMid g (Aim.unguarded fun w => w.idealOn Task.blurred))
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩ (fun w a κ s F ok => ?_) c1 (heldPay g) A Held.init).trans_eq ?_
  · have form (aim : Aim G) : avg ((heldMid g aim).firstCommit w a κ s) F =
        avg ((mode' Task.plan (heldOn G g midWide State.ideal) true aim G.maxRuns).firstCommit w a κ s) fun r => avg (each 1301 fun _ => gauss sW) fun u =>
          F (r.1 + fun j => Pi.single .wideMask (if a.transcript.task matches .keygen _ ∧ a.transcript.task.IsLeader j then wideVals u else 0), r.2) :=
      (Up.mean_bind ..).trans (congrArg _ (funext fun r => (Up.mean_bind ..).trans ((Up.mean_map ..).trans
        (congrArg _ (funext fun u => Up.mean_pure ..)))))
    have one : 1 ≤ (if a.transcript.task.cap.1 = 1 then ENNReal.ofReal (Real.exp (2 ^ (-76.4 : ℝ))) else 1) := by split_ifs; exacts [c1, le_rfl]
    rw [form, form]
    generalize hc : (if a.transcript.task.cap.1 = 1 then ENNReal.ofReal (Real.exp (2 ^ (-76.4 : ℝ))) else 1) = c at one ⊢
    simp only [mode']
    split_ifs
    · exact le_mul_of_one_le_left' one
    · refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (Up.mean_map ..).symm))
      refine (Up.mean_bind ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (Up.mean_bind ..).symm))
      subst hc
      simp only [Aim.unguarded, Up.mean_map]
      exact ideal_le hG w a κ ok _
    · exact le_mul_of_one_le_left' one
  · rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
end MoulinHelped.Adaptive
