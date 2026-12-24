import NistP.GoSmall.Asm.Runs.Woven
/-! # The lanes of scanPairs: 16 groups, coordinate 0 -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem lane16x0x0 : wovenOk 16 0 0 (woven16x0.getD 0 default) = true := by kernel_decide
theorem lane16x0x1 : wovenOk 16 0 1 (woven16x0.getD 1 default) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
