import Graupel.IdealKeygen.Refused.Proof
/-! # The top theorems on Graupel after the ideal key generation, with commands to reshare made void -/
namespace Graupel.IdealKeygen.Refused
theorem unforgeable : Unforgeable := Deaf.unforgeable
theorem quantum_unforgeable : QuantumUnforgeable := Deaf.quantum
theorem carries : Carries := Deaf.carries
theorem lifts : Lifts := Deaf.lifted
theorem at_least : Stricter := Deaf.atLeast
end Graupel.IdealKeygen.Refused
