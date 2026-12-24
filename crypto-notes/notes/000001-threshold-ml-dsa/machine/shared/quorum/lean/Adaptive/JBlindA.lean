import Moulin.JRelDef
import Model.AX.Set
/-! The specification reads no corrupt set: runs. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical
variable {U : Setup} {c g} {o : Ops}
theorem bl_emit : @Spec.emit o (U.recor c g) = @Spec.emit o U := rfl
theorem bl_receive : Spec.receive o (U.recor c g) = Spec.receive o U := rfl
theorem bl_passed : Spec.passed o (U.recor c g) = Spec.passed o U := rfl
theorem bl_alone (hd) : alone ((U.recor c g).par hd) = alone (U.par hd) := rfl
theorem bl_stop (hd) : ((U.recor c g).par hd).stop = (U.par hd).stop := rfl
theorem bl_lst (hd) : ((U.recor c g).par hd).lst = (U.par hd).lst := rfl
theorem bl_word (hd) : Spec.innerWord o ((U.recor c g).par hd) = Spec.innerWord o (U.par hd) := rfl
theorem bl_checks (hd) : Spec.runChecks o ((U.recor c g).par hd) = Spec.runChecks o (U.par hd) := rfl
theorem bl_aud (hd) : audOf ((U.recor c g).par hd) = audOf (U.par hd) := rfl
theorem bl_run : Spec.run o (U.recor c g) = Spec.run o U := by
  funext P rid x sm rc; unfold Spec.run; dsimp only
  rw [bl_emit, bl_receive, bl_passed, bl_alone, bl_stop, bl_lst, bl_word, bl_checks, bl_aud]
theorem bl_keygen : Spec.keygen o (U.recor c g) = Spec.keygen o U := rfl
theorem bl_batch : Spec.batch o (U.recor c g) = Spec.batch o U := rfl
theorem bl_last : Spec.last o (U.recor c g) = Spec.last o U := rfl
theorem bl_sreply : Spec.reply o (U.recor c g) = Spec.reply o U := by
  funext P x sm rc; unfold Spec.reply; rw [bl_run, bl_keygen, bl_batch, bl_last]
end Threshold.Moulin
