import NistP.GoSmall.Asm.EvalAvx2
import NistP.GoSmall.Check.Find30
import NistP.Kernel.For.Covers
/-! # The checks of update30 -/
namespace NistP.GoSmall.Asm.Runs
open Isa Divide30
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem update30 : updateOk avx2 0 (value% (stepsOf avx2 (updateRest avx2 0))) (value% (updateHeads avx2 0)) = true := by kernel_decide
theorem update30Last : updateOk avx2 (2 ^ 29) (value% (stepsOf avx2 (updateRest avx2 (2 ^ 29)))) (value% (updateHeads avx2 (2 ^ 29))) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
