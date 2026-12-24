import NistP.GoSmall.Asm.Runs.Woven
/-! # Runs of scanPairs521: 8 groups, coordinate 1 -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem woven521x8x1x2 : wovenRuns avx2 "Lgo_scanpairs521" 10 8 1 woven8x1 2 (value% (wovenSplit avx2 "Lgo_scanpairs521" 10 8 1 3)) = true := by kernel_decide
theorem woven521x8x1x3 : wovenRuns avx2 "Lgo_scanpairs521" 10 8 1 woven8x1 3 (value% (wovenSplit avx2 "Lgo_scanpairs521" 10 8 1 4)) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
