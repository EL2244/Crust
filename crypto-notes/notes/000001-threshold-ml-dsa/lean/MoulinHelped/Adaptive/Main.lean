import MoulinHelped.Adaptive.Proof.All
/-! # The theorems for helped Moulin under corruption during the game -/
open MoulinMajority
namespace MoulinHelped.Adaptive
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
theorem missed_lie_is_rare : Lies := lies splitsEver
theorem false_share_is_rare : Splits := splits
theorem figure : Figure := figure_holds
end MoulinHelped.Adaptive
