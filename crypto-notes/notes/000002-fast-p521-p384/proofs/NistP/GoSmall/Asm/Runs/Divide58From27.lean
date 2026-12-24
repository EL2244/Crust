import NistP.GoSmall.Asm.EvalAvx2
import NistP.GoSmall.Check.Find30
import NistP.Kernel.For.Covers
/-! # Exits of divide30 with 58 passes -/
namespace NistP.GoSmall.Asm.Runs
open Isa Divide30
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem exits58_27 : partOk avx2 (value% (passFind avx2).1) 58 27 12 (value% (restFind avx2 (passFind avx2).1 58 true)) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
