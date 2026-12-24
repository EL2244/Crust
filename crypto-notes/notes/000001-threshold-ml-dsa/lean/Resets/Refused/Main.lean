import Resets.Refused.Proof
import Resets.Refused.Witness.Proof
/-! # The compilers on logs with voided commands: the top theorems -/
namespace Resets.Refused
theorem guarded : Guarded := Proof.guarded
theorem keyed : Keyed := Proof.keyed
theorem sealed : Sealed := Proof.sealed
theorem padded : Padded := Proof.padded
theorem keyedDigests : KeyedDigests := Proof.keyedDigests
theorem paddedDigests : PaddedDigests := Proof.paddedDigests
theorem keyedNamed : KeyedNamed := Proof.keyedNamed
theorem paddedNamed : PaddedNamed := Proof.paddedNamed
theorem below : Below := Proof.below
theorem composed : Composed := Proof.composed
theorem unfitted : Unfitted := Proof.unfitted
theorem won : Witness.Won := Witness.wonHolds
theorem stricter : Stricter := Proof.stricter
end Resets.Refused
