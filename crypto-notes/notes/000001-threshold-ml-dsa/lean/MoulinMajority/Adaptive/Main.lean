import MoulinMajority.Adaptive.Proof.All
/-! # The theorems for corruption during the game -/
namespace MoulinMajority.Adaptive
theorem simulation : SimulatedFalls := simulated_holds
theorem unforgeable : Unforgeable := (bounds_of simulation).1
theorem unforgeable_quantum : UnforgeableQuantum := (bounds_of simulation).2.1
theorem secret : Secret := (bounds_of simulation).2.2.1
theorem secret_quantum : SecretQuantum := (bounds_of simulation).2.2.2.1
theorem unforgeable_from_stock : UnforgeableFromStock := (bounds_of simulation).2.2.2.2.1
theorem unforgeable_from_lattices : UnforgeableFromLattices := (bounds_of simulation).2.2.2.2.2
theorem bounds_from_simulation : FromSimulation := bounds_of
theorem forger_is_algorithm : ForgerIsAlgorithm := forger_of profilesFalls
theorem finder_is_algorithm : FinderIsAlgorithm := finder_of profilesFalls
theorem oracles_passed : OraclesPassed := oracles_hold
theorem figure : Figure := figure_holds
end MoulinMajority.Adaptive
