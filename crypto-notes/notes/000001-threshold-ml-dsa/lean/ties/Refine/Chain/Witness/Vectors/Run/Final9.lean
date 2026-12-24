import Refine.Chain.Witness.Vectors.Check
/-! # Verify on the finalize votes for header 9, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000

theorem vote9By0 : verifies ml65 keyA0 (signed digest0 0 vote9) final9By0 [] true = true := by decide +kernel
theorem vote9By2 : verifies ml65 keyA2 (signed digest0 2 vote9) final9By2 [] true = true := by decide +kernel
theorem vote9By3 : verifies ml65 keyA3 (signed digest0 3 vote9) final9By3 [] true = true := by decide +kernel

end Refine.Chain.Witness.Vectors
