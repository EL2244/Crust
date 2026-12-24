import NistP.GoSmall.Asm.Runs.Strips
/-! # The checks of units on runs -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem add384 : ∃ U : Strip, (U.formed ifma "Lgo_sum384" 8 4 1 0 false false (11 * 1032, 0) cuts.add_384 && U.ok ifma) = true := ⟨value% (sum "Lgo_sum384" 8 0 cuts.add_384), by kernel_decide⟩

theorem sub384 : ∃ U : Strip, (U.formed ifma "Lgo_sum384" 8 4 1 (2 ^ 64 - 1) false false (11 * 1032, 0) cuts.sub_384 && U.ok ifma) = true := ⟨value% (sum "Lgo_sum384" 8 (2 ^ 64 - 1) cuts.sub_384), by kernel_decide⟩

theorem spread384 : ∃ U : Strip, (U.formed ifma "Lgo_move384" 8 4 2 0 true false (11 * 1032, 0) (Strip.latter 8) && U.ok ifma) = true := ⟨value% (move "Lgo_move384" 8 0), by kernel_decide⟩

theorem move384 : ∃ U : Strip, (U.formed ifma "Lgo_move384" 8 4 2 1 false false (11 * 1032, 0) (Strip.latter 8) && U.ok ifma) = true := ⟨value% (move "Lgo_move384" 8 1), by kernel_decide⟩

end NistP.GoSmall.Asm.Runs
