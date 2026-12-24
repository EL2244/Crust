import Adaptive.JBlindB
import SpongeJoin.JRelDef
/-! What depends on ML-KEM or on the pad in Adaptive/JBlindB, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]
variable {U : Setup} {c g} {o : Ops}
theorem bl_sfirst : Ora.first o (U.recor c g) = Ora.first o U := rfl
attribute [local irreducible] Ora.first Spec.reply Spec.steps Spec.stepPlan in
theorem bl_call : Ora.call o (U.recor c g) = Ora.call o U := by
  funext P e inp msg; unfold Ora.call; rw [bl_sfirst, bl_sreply, bl_steps, bl_plan]; rfl
end Threshold.Moulin.Ora
