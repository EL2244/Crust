import Fips204.Witness.Check
/-! # One run of the twins in the kernel: a published key, a challenge under it, and the product of the challenge with the key -/
namespace Refine.RangeKeys.Honest
open Fips204 Fips204.Witness Fips204.Twin
set_option maxRecDepth 100000

/-- The challenge on the empty message with w₁ = 0 is full, and c t₁ 2^d has a coefficient far from 0. -/
noncomputable def far (Z : ℕ) (pk : Bytes) : Bool := hash pk 64 fun tr => hash (tr ++ [0, 0]) 64 fun mu =>
  hash (mu ++ .replicate 768 0) 48 fun ct => ball ml65 Z ct fun C => now (piece (num pk) 32 320) fun t =>
    now (inttN Z (mulN C (nttN Z (mkq fun x => dig 10 t x * 8192)))) fun w =>
      !allN 256 fun j => !(Nat.blt 1700000 (val w j) && Nat.blt (val w j) 6600000)
theorem far_check : now zetasN (fun Z => keyT ml65 Z key65.seed fun _ pk _ => far Z pk) = true := by decide +kernel

end Refine.RangeKeys.Honest
