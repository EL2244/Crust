import NistP.GoSmall.Asm.Runs.Woven
/-! # Runs of scanPairs384: 16 groups, coordinate 0 -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem woven384x16x0x0 : wovenRuns avx2 "Lgo_scanpairs384" 8 16 0 woven16x0 0 (value% (wovenSplit avx2 "Lgo_scanpairs384" 8 16 0 1)) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
