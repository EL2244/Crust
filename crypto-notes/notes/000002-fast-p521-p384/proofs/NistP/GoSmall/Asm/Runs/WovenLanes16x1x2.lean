import NistP.GoSmall.Asm.Runs.Woven
/-! # The lanes of scanPairs: 16 groups, coordinate 1 -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem lane16x1x2 : wovenOk 16 1 2 (woven16x1.getD 2 default) = true := by kernel_decide
theorem lane16x1x3 : wovenOk 16 1 3 (woven16x1.getD 3 default) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
