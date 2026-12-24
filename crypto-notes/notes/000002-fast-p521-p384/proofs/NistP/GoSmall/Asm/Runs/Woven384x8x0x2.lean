import NistP.GoSmall.Asm.Runs.Woven
/-! # Runs of scanPairs384: 8 groups, coordinate 0 -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem woven384x8x0x2 : wovenRuns avx2 "Lgo_scanpairs384" 8 8 0 woven8x0 2 (value% (wovenSplit avx2 "Lgo_scanpairs384" 8 8 0 3)) = true := by kernel_decide
theorem woven384x8x0x3 : wovenRuns avx2 "Lgo_scanpairs384" 8 8 0 woven8x0 3 (value% (wovenSplit avx2 "Lgo_scanpairs384" 8 8 0 4)) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
