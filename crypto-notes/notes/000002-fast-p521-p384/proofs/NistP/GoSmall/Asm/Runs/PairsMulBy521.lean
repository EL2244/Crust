import NistP.GoSmall.Asm.Runs.PairsFind
import NistP.GoSmall.Asm.Pairs521.Code
/-! # The checks of units on runs -/
namespace NistP.GoSmall.Asm.Runs.Pairs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem mulBy521 : ∃ U : Strip, (U.formed avx2 "Lgo_mulpairs521" 10 4 1 0 true true (10 * 1032, 272) pairs521.mul && U.ok avx2) = true :=
  ⟨value% (find "Lgo_mulpairs521" 10 1 0 true true pairs521.mul), by kernel_decide⟩

end NistP.GoSmall.Asm.Runs.Pairs
