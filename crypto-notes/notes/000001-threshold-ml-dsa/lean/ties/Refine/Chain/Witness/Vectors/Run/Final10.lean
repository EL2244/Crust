import Refine.Chain.Witness.Vectors.Check
/-! # Verify on the finalize votes for header 10, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000

theorem vote10By3 : verifies ml65 keyB3 (signed digest9 1 vote10) final10By3 [] true = true := by decide +kernel
theorem vote10By4 : verifies ml65 keyB4 (signed digest9 2 vote10) final10By4 [] true = true := by decide +kernel
theorem vote10By5 : verifies ml65 keyB5 (signed digest9 3 vote10) final10By5 [] true = true := by decide +kernel

end Refine.Chain.Witness.Vectors
