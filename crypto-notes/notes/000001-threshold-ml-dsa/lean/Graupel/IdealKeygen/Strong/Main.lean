import Graupel.Proof.IdealKeygen.Strong.RandomMore
import Graupel.Proof.IdealKeygen.Strong.Seeds
/-! # The top theorems on the strong form by points after the ideal key generation -/
namespace Graupel
open IdealKeygen.Strong
theorem by_points_after_ideal_keygen : IdealKeygen.Strong.Unforgeable := classical_of hops
theorem quantum_by_points_after_ideal_keygen : IdealKeygen.Strong.QuantumUnforgeable := quantum_of hops
theorem by_points_in_clear_after_ideal_keygen : IdealKeygen.Strong.InClear := IdealKeygen.Strong.inClear
theorem by_points_answered_after_ideal_keygen : IdealKeygen.Strong.Answered := IdealKeygen.Strong.answered
theorem by_points_random_functions_after_ideal_keygen :
    IdealKeygen.Strong.Random ∧ RandomFromStandard ∧ RandomAnswered ∧ RandomCounts :=
  ⟨IdealKeygen.Strong.random, randomFromStandard, randomAnswered, randomCounts⟩
theorem by_points_tied_seeds_after_ideal_keygen : IdealKeygen.Strong.Reseeds := IdealKeygen.Strong.reseeds
theorem by_points_costs_after_ideal_keygen : IdealKeygen.Strong.Costs := IdealKeygen.Strong.costs
theorem by_points_named_after_ideal_keygen : IdealKeygen.Strong.Names := IdealKeygen.Strong.names
theorem by_points_lifted_after_ideal_keygen : IdealKeygen.Strong.Lifted := IdealKeygen.Strong.lifted
theorem by_points_from_standard_after_ideal_keygen : IdealKeygen.Strong.FromStandard :=
  IdealKeygen.Strong.fromStandard (classical_of hops) (quantum_of hops)
end Graupel
