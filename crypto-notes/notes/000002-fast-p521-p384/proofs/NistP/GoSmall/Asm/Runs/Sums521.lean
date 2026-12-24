import NistP.GoSmall.Asm.Runs.Strips
/-! # The checks of units on runs -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem add521 : ∃ U : Strip, (U.formed ifma "Lgo_sum521" 11 4 1 0 false false (11 * 1032, 0) cuts.add_521 && U.ok ifma) = true := ⟨value% (sum "Lgo_sum521" 11 0 cuts.add_521), by kernel_decide⟩

theorem sub521 : ∃ U : Strip, (U.formed ifma "Lgo_sum521" 11 4 1 (2 ^ 64 - 1) false false (11 * 1032, 0) cuts.sub_521 && U.ok ifma) = true := ⟨value% (sum "Lgo_sum521" 11 (2 ^ 64 - 1) cuts.sub_521), by kernel_decide⟩

theorem spread521 : ∃ U : Strip, (U.formed ifma "Lgo_move521" 11 4 2 0 true false (11 * 1032, 0) (Strip.latter 11) && U.ok ifma) = true := ⟨value% (move "Lgo_move521" 11 0), by kernel_decide⟩

theorem move521 : ∃ U : Strip, (U.formed ifma "Lgo_move521" 11 4 2 1 false false (11 * 1032, 0) (Strip.latter 11) && U.ok ifma) = true := ⟨value% (move "Lgo_move521" 11 1), by kernel_decide⟩

end NistP.GoSmall.Asm.Runs
