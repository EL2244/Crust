import Refine.Chain.Witness.Vectors.Check
/-! # Verify on the votes shown as evidence, run in the kernel -/
namespace Refine.Chain.Witness.Vectors
open Fips204 Fips204.Witness
open _root_.Consensus (be)
set_option maxRecDepth 100000

theorem skip12 : verifies ml65 keyA2 (signed digest0 2 (.nullify 0 12)) skip12By2 [] true = true := by decide +kernel
theorem otherSkip : verifies ml65 keyA2 (signed digest0 2 (.nullify 0 12)) (bump 100 skip12By2) [] false = true := by decide +kernel
theorem movedSkip : verifies ml65 keyA2 (signed digest0 2 (.nullify 0 12)) skip11By2 [] false = true := by decide +kernel
theorem otherSecond : verifies ml65 keyA2 (signed digest0 2 vote9) (bump 100 final9By2) [] false = true := by decide +kernel
theorem shakeSkip : Twin.hash skip11By2 32 (fun y => decide (y = sumNullify)) = true := by decide +kernel

end Refine.Chain.Witness.Vectors
