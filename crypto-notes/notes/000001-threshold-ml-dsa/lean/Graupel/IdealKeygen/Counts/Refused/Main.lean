import Graupel.IdealKeygen.Counts.Refused.Proof
/-! # The top theorems on the further counts after the ideal key generation, with commands to reshare made void -/
namespace Graupel.IdealKeygen.Counts.Refused
theorem unforgeable_at_opening : AtOpening := Deaf.atOpening
theorem unforgeable_from_one_coin : FromOneCoin := Deaf.fromOneCoin
theorem quantum_unforgeable_from_one_coin : QuantumFromOneCoin := Deaf.quantumFromOneCoin
theorem lifts : Lifts := Deaf.lifted
theorem carries : Carries := Deaf.carries
theorem at_least : Stricter := Deaf.atLeast
end Graupel.IdealKeygen.Counts.Refused
