import NistP.GoSmall.Asm.Runs.Woven
/-! # The lanes of scanPairs: 16 groups, coordinate 0 -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem lane16x0x2 : wovenOk 16 0 2 (woven16x0.getD 2 default) = true := by kernel_decide
theorem lane16x0x3 : wovenOk 16 0 3 (woven16x0.getD 3 default) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
