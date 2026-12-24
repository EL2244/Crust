import MoulinMajority.Threshold.Refused.Proof
/-! # The theorems in the common threshold game, in the model that bears all corrupt parties -/
namespace MoulinMajority.Threshold.Refused
theorem in_our_game : InOurGame := Proof.inOurGame
theorem unforgeable : Unforgeable := Proof.unforgeable
theorem unforgeable_quantum : UnforgeableQuantum := Proof.quantum
theorem unforgeable_from_standard : UnforgeableFromStandard := Proof.standard
end MoulinMajority.Threshold.Refused
