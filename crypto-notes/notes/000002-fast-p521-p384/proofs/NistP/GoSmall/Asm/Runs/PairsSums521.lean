import NistP.GoSmall.Asm.Runs.PairsFind
import NistP.GoSmall.Asm.Pairs521.Code
/-! # The checks of units on runs -/
namespace NistP.GoSmall.Asm.Runs.Pairs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem add521 : ∃ U : Strip, (U.formed avx2 "Lgo_sumpairs521" 10 4 1 0 false false (10 * 1032, 0) pairs521.add && U.ok avx2) = true :=
  ⟨value% (find "Lgo_sumpairs521" 10 1 0 false false pairs521.add), by kernel_decide⟩

theorem sub521 : ∃ U : Strip, (U.formed avx2 "Lgo_sumpairs521" 10 4 1 (2 ^ 64 - 1) false false (10 * 1032, 0) pairs521.sub && U.ok avx2) = true :=
  ⟨value% (find "Lgo_sumpairs521" 10 1 (2 ^ 64 - 1) false false pairs521.sub), by kernel_decide⟩

theorem spread521 : ∃ U : Strip, (U.formed avx2 "Lgo_movepairs521" 10 4 2 0 true false (10 * 1032, 0) (Strip.latter 10) && U.ok avx2) = true :=
  ⟨value% (find "Lgo_movepairs521" 10 2 0 true false (Strip.latter 10)), by kernel_decide⟩

theorem move521 : ∃ U : Strip, (U.formed avx2 "Lgo_movepairs521" 10 4 2 1 false false (10 * 1032, 0) (Strip.latter 10) && U.ok avx2) = true :=
  ⟨value% (find "Lgo_movepairs521" 10 2 1 false false (Strip.latter 10)), by kernel_decide⟩

end NistP.GoSmall.Asm.Runs.Pairs
