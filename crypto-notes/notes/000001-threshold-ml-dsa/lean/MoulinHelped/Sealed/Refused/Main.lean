import MoulinHelped.Sealed.Refused.Proof
/-! # The sealed layer of helped Moulin when commands to reshare do not lose the key: the theorems -/
namespace MoulinHelped.Sealed.Refused.Main
theorem meets : Meets := Proof.meets
theorem stricter : Stricter := Proof.stricter'
theorem unforgeable : Unforgeable := Proof.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := Proof.quantum
end MoulinHelped.Sealed.Refused.Main
