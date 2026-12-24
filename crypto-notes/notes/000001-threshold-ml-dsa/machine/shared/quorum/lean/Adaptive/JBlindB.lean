import Adaptive.JBlindA
/-! The specification reads no corrupt set: calls. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {U : Setup} {c g} {o : Ops}
theorem bl_sfirst : Spec.first o (U.recor c g) = Spec.first o U := rfl
theorem bl_online : Spec.online o (U.recor c g) = Spec.online o U := rfl
theorem bl_plan : Spec.stepPlan (U.recor c g) = Spec.stepPlan U := rfl
attribute [local irreducible] Spec.online in
theorem bl_steps : Spec.steps o (U.recor c g) = Spec.steps o U := by
  funext P rid cs k φ t r b; unfold Spec.steps; rw [bl_online]; rfl
attribute [local irreducible] Spec.first Spec.reply Spec.steps Spec.stepPlan in
theorem bl_call : Spec.call o (U.recor c g) = Spec.call o U := by
  funext P e inp msg; unfold Spec.call; rw [bl_sfirst, bl_sreply, bl_steps, bl_plan]; rfl
end Threshold.Moulin
