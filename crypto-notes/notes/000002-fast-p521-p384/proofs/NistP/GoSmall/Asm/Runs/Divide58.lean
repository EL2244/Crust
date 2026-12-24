import NistP.GoSmall.Asm.EvalAvx2
import NistP.GoSmall.Check.Find30
import NistP.Kernel.For.Covers
/-! # The check of divide30 with 58 passes -/
namespace NistP.GoSmall.Asm.Runs
open Isa Divide30
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pass58 : passOk avx2 (value% (passFind avx2).1) (value% (passFind avx2).2) = true := by kernel_decide
theorem divide58 : divideOk avx2 (value% (passFind avx2).1) 58 false (value% (restFind avx2 (passFind avx2).1 58 false)) (value% (divideHeads avx2 58 false)) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
