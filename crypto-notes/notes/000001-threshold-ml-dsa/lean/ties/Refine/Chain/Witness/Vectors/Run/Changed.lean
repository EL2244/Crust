import Refine.Chain.Witness.Vectors.Check
/-! # Verify on changed signatures, headers and views, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000

theorem otherView : verifies ml65 keyA0 (signed digest0 0 (.finalize ⟨0, 13, 11, digest9⟩)) final9By0 [] false = true := by decide +kernel
theorem otherBody : labelledT "simplex-lists/header" (bump 199 header9) (fun y =>
    verifies ml65 keyA0 (signed digest0 0 (.finalize ⟨0, 12, 11, y⟩)) final9By0 [] false) = true := by decide +kernel
theorem otherVote : verifies ml65 keyA3 (signed digest0 3 vote9) (bump 100 final9By3) [] false = true := by decide +kernel
theorem otherClaim : verifies ml65 keyA2 (signed digest0 2 claim9) (bump 100 attest9By2) [] false = true := by decide +kernel

end Refine.Chain.Witness.Vectors
