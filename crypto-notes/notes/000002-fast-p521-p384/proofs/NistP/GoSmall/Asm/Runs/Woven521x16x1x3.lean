import NistP.GoSmall.Asm.Runs.Woven
/-! # Runs of scanPairs521: 16 groups, coordinate 1 -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem woven521x16x1x3 : wovenRuns avx2 "Lgo_scanpairs521" 10 16 1 woven16x1 3 (value% (wovenSplit avx2 "Lgo_scanpairs521" 10 16 1 4)) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
