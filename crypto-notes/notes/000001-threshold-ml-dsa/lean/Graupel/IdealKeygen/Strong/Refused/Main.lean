import Graupel.IdealKeygen.Strong.Refused.Proof
/-! # The top theorems by points after the ideal key generation, with commands to reshare made void -/
namespace Graupel.IdealKeygen.Strong.Refused
theorem by_points : Unforgeable := Proof.unforgeable
theorem quantum_by_points : QuantumUnforgeable := Proof.quantum
theorem carries : Carries := Proof.carries
end Graupel.IdealKeygen.Strong.Refused
