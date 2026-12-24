import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Unregistered.Statement.Games.Message
/-! # Data for witnesses on the claim on the record table

This module defines data for witnesses on the claims of an inner proof in the form for unregistered keys, chiefly on a seventh claim, whose value is that of the
record table RT (section 4 of specs/unregistered-keys.md). The data are two keys that differ in bit 0 of rho, two values of mu and the claim data of one inner proof. -/
open Aggregate.Circuit.Rounds.Circ.Slot

open Finset Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim

namespace Aggregate.Circuit.Unregistered.Gm.Wit

/-- A key of 1,952 bytes. Its first byte is 1 if `b` is true and 0 otherwise, and all other bytes are zero. So the two
keys differ only in bit 0 of rho. -/
def key (b : Bool) : List Octet := (if b then 1 else 0) :: List.replicate 1951 0
/-- A value of the message hash mu, 64 bytes long. Its first byte is 1 if `b` is true and 0 otherwise, and all other bytes
are zero. -/
def muW (b : Bool) : List Octet := (if b then 1 else 0) :: List.replicate 63 0

section Any
variable {E : Type} [Field E]

/-- The claim data of an inner proof whose point on the record table selects address 120 of slot 16, which holds word 0 of
the first record's key. The slot point `cs` has the bits of 16, the word point `cw` has the bits of 120, and the
claimed value is `Pv`. All other fields are zero. -/
def innerW (Pv : E) : InnerK E :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0,
    fun i => Each.el ((16 : ℕ).testBit i), fun i => Each.el ((120 : ℕ).testBit i), Pv⟩

end Any

end Aggregate.Circuit.Unregistered.Gm.Wit
