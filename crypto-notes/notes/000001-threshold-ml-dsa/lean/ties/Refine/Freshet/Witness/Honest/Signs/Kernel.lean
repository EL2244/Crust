import Fips204.Witness.Check
/-! # One run of the twins in the kernel: a published key, and a challenge under it -/
namespace Refine.Freshet.Prepare.Honest.Signing
open Fips204 Fips204.Witness Fips204.Twin
set_option maxRecDepth 100000

/-- The challenge on a salt of zeros and the message of the first view, with w₁ = 0, is full. -/
noncomputable def fills (Z : ℕ) (pk : Bytes) : Bool := hash pk 64 fun tr =>
  hash (tr ++ ([0, 0] ++ (.replicate 48 0 ++ (.replicate 8 0 ++ [1, 1])))) 64 fun mu =>
    hash (mu ++ .replicate 768 0) 48 fun ct => ball ml65 Z ct fun _ => true
theorem fills_check : now zetasN (fun Z => keyT ml65 Z key65.seed fun _ pk _ => fills Z pk) = true := by decide +kernel

end Refine.Freshet.Prepare.Honest.Signing
