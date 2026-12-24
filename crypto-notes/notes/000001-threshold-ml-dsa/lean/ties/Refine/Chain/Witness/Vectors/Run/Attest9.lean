import Refine.Chain.Witness.Vectors.Check
/-! # Verify on the attestations of header 9, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000

theorem claim9By0 : verifies ml65 keyA0 (signed digest0 0 claim9) attest9By0 [] true = true := by decide +kernel
theorem claim9By1 : verifies ml65 keyA1 (signed digest0 1 claim9) attest9By1 [] true = true := by decide +kernel
theorem claim9By2 : verifies ml65 keyA2 (signed digest0 2 claim9) attest9By2 [] true = true := by decide +kernel

end Refine.Chain.Witness.Vectors
