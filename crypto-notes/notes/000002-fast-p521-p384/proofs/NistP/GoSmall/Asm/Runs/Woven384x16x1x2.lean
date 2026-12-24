import NistP.GoSmall.Asm.Runs.Woven
/-! # Runs of scanPairs384: 16 groups, coordinate 1 -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem woven384x16x1x2 : wovenRuns avx2 "Lgo_scanpairs384" 8 16 1 woven16x1 2 (value% (wovenSplit avx2 "Lgo_scanpairs384" 8 16 1 3)) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
