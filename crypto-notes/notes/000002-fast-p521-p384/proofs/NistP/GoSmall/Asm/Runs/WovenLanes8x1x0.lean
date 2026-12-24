import NistP.GoSmall.Asm.Runs.Woven
/-! # The lanes of scanPairs: 8 groups, coordinate 1 -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem lane8x1x0 : wovenOk 8 1 0 (woven8x1.getD 0 default) = true := by kernel_decide
theorem lane8x1x1 : wovenOk 8 1 1 (woven8x1.getD 1 default) = true := by kernel_decide
theorem lane8x1x2 : wovenOk 8 1 2 (woven8x1.getD 2 default) = true := by kernel_decide
theorem lane8x1x3 : wovenOk 8 1 3 (woven8x1.getD 3 default) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
