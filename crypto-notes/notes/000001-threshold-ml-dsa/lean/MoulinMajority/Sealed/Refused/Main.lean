import MoulinMajority.Sealed.Refused.Proof
/-! # The sealed layer of majority Moulin when commands to reshare do not lose the key: the theorems -/
namespace MoulinMajority.Sealed.Refused.Main
theorem meets : Meets := Proof.meets
theorem stricter : Stricter := Proof.stricter'
theorem unforgeable : Unforgeable := Proof.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := Proof.quantum
end MoulinMajority.Sealed.Refused.Main
