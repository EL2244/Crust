import NistP.GoSmall.Asm.Runs.Woven
/-! # Runs of scanPairs521: 8 groups, coordinate 1 -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem woven521x8x1x0 : wovenRuns avx2 "Lgo_scanpairs521" 10 8 1 woven8x1 0 (value% (wovenSplit avx2 "Lgo_scanpairs521" 10 8 1 1)) = true := by kernel_decide
theorem woven521x8x1x1 : wovenRuns avx2 "Lgo_scanpairs521" 10 8 1 woven8x1 1 (value% (wovenSplit avx2 "Lgo_scanpairs521" 10 8 1 2)) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
