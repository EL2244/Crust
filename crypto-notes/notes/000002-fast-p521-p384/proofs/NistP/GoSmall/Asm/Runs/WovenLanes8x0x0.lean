import NistP.GoSmall.Asm.Runs.Woven
/-! # The lanes of scanPairs: 8 groups, coordinate 0 -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem lane8x0x0 : wovenOk 8 0 0 (woven8x0.getD 0 default) = true := by kernel_decide
theorem lane8x0x1 : wovenOk 8 0 1 (woven8x0.getD 1 default) = true := by kernel_decide
theorem lane8x0x2 : wovenOk 8 0 2 (woven8x0.getD 2 default) = true := by kernel_decide
theorem lane8x0x3 : wovenOk 8 0 3 (woven8x0.getD 3 default) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
