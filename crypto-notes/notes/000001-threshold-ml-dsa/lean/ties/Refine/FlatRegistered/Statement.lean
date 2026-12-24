import Refine.FlatRegistered.Statement.Registered

/-! # The crate aggregate-flat-verify-registered refines the check on registered keys at 142 bits

The claims of refinement hold for each function in place of SHA-512. The claims on registration, on the check and on the
game stand in Statement/Registered, with their limits. -/

namespace Refine.FlatRegistered
open Aeneas Aeneas.Std aggregate_flat_verify_registered
open Refine.Aggregate (bytes)

/-- formatted gives the string M' of the standard's pure form, for texts of 2^30 bytes at most. -/
def Formats : Prop := ∀ ctx text : Slice U8, (ctx.length ≤ 255 → text.length ≤ 2 ^ 30) →
  statement.formatted ctx text ⦃ r => r.map (fun v => bytes v.val) =
    if ctx.length ≤ 255 then some (0 :: .ofNat _ ctx.length :: (bytes ctx.val ++ bytes text.val)) else none ⦄

/-- **Refinement.** The calls of the registered form, and formatted, give what the model gives. -/
def Claim : Prop := Listed.Claim ∧ Formats

end Refine.FlatRegistered
