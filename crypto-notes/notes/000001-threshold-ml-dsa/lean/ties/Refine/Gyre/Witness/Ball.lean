import Refine.Gyre.Witness.Keys
/-! # ExpandA on the zero seed, in the kernel -/
namespace Refine.Gyre.Witness
open Fips204 Fips204.Witness Fips204.Twin
set_option maxRecDepth 100000

theorem zero_check : (matrix ml65 (.replicate 32 0) fun _ => true) = true := by decide +kernel
theorem zero_expands : (expandA ml65 real bnd (.replicate 32 0)).isSome := by
  obtain ⟨A, e, -⟩ := matrix_spec zero_check
  rw [e]; rfl
end Refine.Gyre.Witness
