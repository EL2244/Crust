import Graupel.Keygen.Quantum.Joins.Refused.Proof
/-! # Graupel with no dealer, against quantum adversaries, when refused commands to reshare count for nothing: the theorems -/
namespace Graupel.Keygen.Quantum.Joins.Refused
theorem carries : Carries := Proof.carries
theorem unforgeable : Unforgeable := Proof.unforgeable
theorem resharing : Resharing := Proof.resharing
end Graupel.Keygen.Quantum.Joins.Refused
