import NistP.GoSmall.Asm.Eval
/-! # The checks of update -/
namespace NistP.GoSmall.Asm.Runs
open Isa Divide
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem update0 : updateOk ifma 0 (value% (stepsOf ifma (updateRest ifma 0))) (value% (updateHeads ifma 0)) = true := by kernel_decide
theorem update1 : updateOk ifma (2 ^ 47) (value% (stepsOf ifma (updateRest ifma (2 ^ 47)))) (value% (updateHeads ifma (2 ^ 47))) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
