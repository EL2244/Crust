import NistP.GoSmall.Asm.Eval
import NistP.GoSmall.Check.LagFind
/-! # The checks of divideNEON -/
namespace NistP.GoSmall.Asm.Runs
open Isa NistP.GoSmall.Asm.Lag
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def group : Contract := value% (passFound armv8)
theorem lagPass : passOk armv8 group (value% (passSteps armv8)) = true := by kernel_decide
theorem secret31 : secretOk armv8 group 31 (value% (secretSteps armv8 31)) = true := by kernel_decide
theorem shown31 : shownOk armv8 group 31 (value% (shownSteps armv8 31)) = true := by kernel_decide
theorem secret41 : secretOk armv8 group 41 (value% (secretSteps armv8 41)) = true := by kernel_decide
theorem shown41 : shownOk armv8 group 41 (value% (shownSteps armv8 41)) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
