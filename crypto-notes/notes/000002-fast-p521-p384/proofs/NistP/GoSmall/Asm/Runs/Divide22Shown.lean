import NistP.GoSmall.Asm.Eval
/-! # The check of divide with 22 passes -/
namespace NistP.GoSmall.Asm.Runs
open Isa Divide
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem pass22Shown : passOk ifma (value% (passFind ifma).1) (value% (passFind ifma).2) = true := by kernel_decide
theorem divide22Shown : divideOk ifma (value% (passFind ifma).1) 22 true (value% (restFind ifma (passFind ifma).1 22 true)) (value% (divideHeads ifma 22 true)) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
