import Graupel.Resets.Keys.Proof.All
import Graupel.Resets.Keys.Proof.Whole
/-! # The top theorems on Graupel under copies, after an altered dealer and after the ideal key generation -/
namespace Graupel.Resets
theorem unforgeable_after_tampering : After.Altered := After.altered After.hops
theorem unforgeable_after_ideal_keygen : After.AfterIdeal := After.afterIdeal After.hops
theorem whole_narrowed : After.Whole.Narrowed := After.Whole.narrowed
theorem whole_same : After.Whole.Same := After.Whole.same
theorem whole_after_tampering : After.Whole.Altered := After.Whole.altered unforgeable_after_tampering
theorem whole_after_ideal_keygen : After.Whole.AfterIdeal := After.Whole.afterIdeal unforgeable_after_ideal_keygen
namespace After
theorem solver_costs : Costs := counted fronted imitated keyed
theorem solvers_named : Solver.Names := Solver.names
theorem from_standard : FromStandard := fromStandard unforgeable_after_tampering unforgeable_after_ideal_keygen
end After
end Graupel.Resets
