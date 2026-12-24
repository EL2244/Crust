import NistP.GoSmall.Asm.Eval
/-! # The checks of scanThree -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem three : (armv8.labels.lookup "Lgo_scanthree").any (threeOk armv8 · [1, 2, 4, 8, 16, 32, 64] [6, 9]
    (value% (Three.find armv8 (entryOf armv8 "Lgo_scanthree") [1, 2, 4, 8, 16, 32, 64] [6, 9]))) = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
