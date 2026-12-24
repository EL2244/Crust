import Graupel.Proof.IdealKeygen.Written.Corollaries
import Graupel.Proof.IdealKeygen.Written.Drawn
import Graupel.Proof.IdealKeygen.Written.Order
/-! # Graupel after the ideal key generation: the first online round, tied seeds, and one coin with random functions

The statements are Opened, OpenedCorollaries, Tied, Written and WrittenCorollaries in Graupel/Statement/IdealKeygen, and the
controls are in Graupel/Witness/IdealKeygen/CountsSpec. -/
namespace Graupel
theorem unforgeable_at_opening_after_ideal_keygen : IdealKeygen.Opened.Unforgeable := IdealKeygen.Opened.unforgeable
theorem quantum_unforgeable_at_opening_after_ideal_keygen : IdealKeygen.Opened.QuantumUnforgeable := IdealKeygen.Opened.quantumUnforgeable
theorem opening_earlier_after_ideal_keygen : IdealKeygen.Opened.Earlier := IdealKeygen.Opened.earlier
theorem costs_at_opening_after_ideal_keygen : IdealKeygen.Opened.Costs := IdealKeygen.Opened.costs
theorem solvers_named_at_opening_after_ideal_keygen : IdealKeygen.Opened.Solver.Named := IdealKeygen.Opened.Solver.named
theorem solvers_lifted_at_opening_after_ideal_keygen : IdealKeygen.Opened.Solver.Lifted := IdealKeygen.Opened.Solver.lifted
theorem ideal_keygen_at_opening_from_standard : IdealKeygen.Opened.FromStandard := IdealKeygen.Opened.fromStandard
theorem standard_solvers_at_opening_after_ideal_keygen : IdealKeygen.Opened.StandardSolvers := IdealKeygen.Opened.standardSolvers
theorem unforgeable_on_tied_seeds : IdealKeygen.Tied.Unforgeable := IdealKeygen.Tied.unforgeable
theorem quantum_unforgeable_on_tied_seeds : IdealKeygen.Tied.QuantumUnforgeable := IdealKeygen.Tied.quantumUnforgeable
theorem solvers_lifted_on_tied_seeds : IdealKeygen.Tied.Keeps ∧ IdealKeygen.Tied.Lifted := ⟨IdealKeygen.Tied.keeps, IdealKeygen.Tied.lifted⟩
theorem unforgeable_from_one_coin : IdealKeygen.Written.Unforgeable := IdealKeygen.Written.unforgeable
theorem quantum_unforgeable_from_one_coin : IdealKeygen.Written.QuantumUnforgeable := IdealKeygen.Written.quantumUnforgeable
theorem one_coin_from_standard : IdealKeygen.Written.FromStandard := IdealKeygen.Written.fromStandard
theorem one_coin_keeps_counts : IdealKeygen.Written.Keeps := IdealKeygen.Written.keeps
theorem one_coin_game_tied : IdealKeygen.Written.Order ∧ IdealKeygen.Written.Ties ∧ IdealKeygen.Written.Still :=
  ⟨IdealKeygen.Written.order, IdealKeygen.Written.ties, IdealKeygen.Written.still⟩
theorem specified_coin_near_uniform : IdealKeygen.Written.Near := IdealKeygen.Written.near
theorem specified_coin_drawn_by_code : IdealKeygen.Written.Drawn := IdealKeygen.Written.drawn
theorem unforgeable_from_specified_coin : IdealKeygen.Written.Specified := IdealKeygen.Written.atSpecified
end Graupel
