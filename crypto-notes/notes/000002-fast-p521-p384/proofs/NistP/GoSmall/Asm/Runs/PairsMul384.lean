import NistP.GoSmall.Asm.Runs.PairsFind
import NistP.GoSmall.Asm.Pairs384.Code
/-! # The checks of units on runs -/
namespace NistP.GoSmall.Asm.Runs.Pairs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem mul384 : ∃ U : Strip, (U.formed avx2 "Lgo_mulpairs384" 8 4 1 1 false true (10 * 1032, 272) pairs384.mul && U.ok avx2) = true :=
  ⟨value% (find "Lgo_mulpairs384" 8 1 1 false true pairs384.mul), by kernel_decide⟩

end NistP.GoSmall.Asm.Runs.Pairs
