import Refine.Chain.Witness.Vectors.Check
/-! # Verify on another parent view and on two more changed signatures, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000

theorem otherParent : verifies ml65 keyA0 (signed digest0 0 (.finalize ⟨0, 12, 10, digest9⟩)) final9By0 [] false = true := by decide +kernel
theorem otherFirst : verifies ml65 keyA0 (signed digest0 0 vote9) (bump 100 final9By0) [] false = true := by decide +kernel
theorem otherLater : verifies ml65 keyB5 (signed digest9 3 vote10) (bump 100 final10By5) [] false = true := by decide +kernel

end Refine.Chain.Witness.Vectors
