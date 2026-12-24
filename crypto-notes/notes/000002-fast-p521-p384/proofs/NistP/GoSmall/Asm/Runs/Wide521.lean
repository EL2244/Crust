import NistP.GoSmall.Asm.Runs.Strips
/-! # The checks of units on runs -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem wide521 : ∃ U : Strip, (U.formed ifma "Lgo_wide521" 11 8 0 0 false true (11 * 1032, 200) cuts.wide_521 && U.ok ifma) = true := ⟨value% (product "Lgo_wide521" 11 8 cuts.wide_521), by kernel_decide⟩

end NistP.GoSmall.Asm.Runs
