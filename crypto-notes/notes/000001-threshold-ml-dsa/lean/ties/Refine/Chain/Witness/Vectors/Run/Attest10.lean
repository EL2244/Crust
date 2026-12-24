import Refine.Chain.Witness.Vectors.Check
/-! # Verify on the attestations of header 10, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000

theorem claim10By3 : verifies ml65 keyB3 (signed digest9 1 claim10) attest10By3 [] true = true := by decide +kernel
theorem claim10By4 : verifies ml65 keyB4 (signed digest9 2 claim10) attest10By4 [] true = true := by decide +kernel
theorem otherClaim10 : verifies ml65 keyB4 (signed digest9 2 claim10) (bump 100 attest10By4) [] false = true := by decide +kernel

end Refine.Chain.Witness.Vectors
