import MoulinMajority.Sessions.Refused.Compiled.Proof
/-! # The compiled forms on logs with voided commands: the top theorems -/
namespace MoulinMajority.Sessions.Refused.Compiled
theorem meets : Meets := Proof.meets
theorem unforgeable_guarded : UnforgeableGuarded := Proof.guarded
theorem unforgeable_sealed : UnforgeableSealed := Proof.sealed
theorem unforgeable_padded : UnforgeablePadded := Proof.padded
end MoulinMajority.Sessions.Refused.Compiled
