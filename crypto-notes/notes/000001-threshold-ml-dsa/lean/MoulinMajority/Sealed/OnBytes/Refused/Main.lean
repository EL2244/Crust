import MoulinMajority.Sealed.OnBytes.Refused.Proof
/-! # The sealed layer of majority Moulin on bytes when commands to reshare do not lose the key: the theorems -/
namespace MoulinMajority.Sealed.OnBytes.Refused.Main
theorem meets : Meets := Proof.meets
theorem stricter : Stricter := Proof.stricter'
theorem unforgeable : Unforgeable := Proof.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := Proof.quantum
end MoulinMajority.Sealed.OnBytes.Refused.Main
