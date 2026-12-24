import Graupel.KeySeed.Refused.Seeds.Proof
/-! # The top theorems on keys from seeds, quantum and strong forms, with commands to reshare made void -/
namespace Graupel.KeySeed.Refused.Seeds
theorem quantum_unforgeable : QuantumUnforgeable := Proof.quantum
theorem by_points : ByPoints := Proof.byPoints
theorem quantum_by_points : QuantumByPoints := Proof.quantumByPoints
theorem strong_forms : Forms := Proof.forms
theorem quantum_strong_forms : QuantumForms := Proof.quantumForms
theorem carries : Carries := Proof.carries
theorem at_least : Stricter := Proof.stricter
end Graupel.KeySeed.Refused.Seeds
