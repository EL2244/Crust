import NistP.GoSmall.Asm.Runs.PairsFind
import NistP.GoSmall.Asm.Pairs384.Code
/-! # The checks of units on runs -/
namespace NistP.GoSmall.Asm.Runs.Pairs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem add384 : ∃ U : Strip, (U.formed avx2 "Lgo_sumpairs384" 8 4 1 0 false false (10 * 1032, 0) pairs384.add && U.ok avx2) = true :=
  ⟨value% (find "Lgo_sumpairs384" 8 1 0 false false pairs384.add), by kernel_decide⟩

theorem sub384 : ∃ U : Strip, (U.formed avx2 "Lgo_sumpairs384" 8 4 1 (2 ^ 64 - 1) false false (10 * 1032, 0) pairs384.sub && U.ok avx2) = true :=
  ⟨value% (find "Lgo_sumpairs384" 8 1 (2 ^ 64 - 1) false false pairs384.sub), by kernel_decide⟩

theorem spread384 : ∃ U : Strip, (U.formed avx2 "Lgo_movepairs384" 8 4 2 0 true false (10 * 1032, 0) (Strip.latter 8) && U.ok avx2) = true :=
  ⟨value% (find "Lgo_movepairs384" 8 2 0 true false (Strip.latter 8)), by kernel_decide⟩

theorem move384 : ∃ U : Strip, (U.formed avx2 "Lgo_movepairs384" 8 4 2 1 false false (10 * 1032, 0) (Strip.latter 8) && U.ok avx2) = true :=
  ⟨value% (find "Lgo_movepairs384" 8 2 1 false false (Strip.latter 8)), by kernel_decide⟩

end NistP.GoSmall.Asm.Runs.Pairs
