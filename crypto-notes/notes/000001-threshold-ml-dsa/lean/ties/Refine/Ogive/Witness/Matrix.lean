import Fips204.Witness.Check
import Fips204.Proof.Sample
import Refine.Mldsa.Abs
/-! # ExpandA on the seed of bytes 255, in the kernel -/
namespace Refine.Ogive.Witness
open Fips204 Fips204.Witness Fips204.Twin
set_option maxRecDepth 100000

theorem ones_check : (matrix ml65 (.replicate 32 255) fun _ => true) = true := by decide +kernel
theorem ones_expand : ∃ B, expandA ml65 real Mldsa.used (.replicate 32 255) = some B := by
  obtain ⟨A, e, -⟩ := matrix_spec ones_check
  exact ⟨_, expandA_keeps _ bnd Mldsa.used (by unfold Bound.Le; decide) _ e⟩
end Refine.Ogive.Witness
