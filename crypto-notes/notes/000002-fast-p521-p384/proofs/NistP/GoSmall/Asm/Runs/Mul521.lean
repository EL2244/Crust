import NistP.GoSmall.Asm.Runs.Strips
/-! # The checks of units on runs -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem mul521 : ∃ U : Strip, (U.formed ifma "Lgo_mul521" 11 4 0 0 false true (11 * 1032, 200) cuts.mul_521 && U.ok ifma) = true := ⟨value% (product "Lgo_mul521" 11 4 cuts.mul_521), by kernel_decide⟩

end NistP.GoSmall.Asm.Runs
