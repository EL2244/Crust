import MoulinMajority.Strong.Proof.Algorithm
import MoulinMajority.Strong.Proof.Bounded
import MoulinMajority.Strong.Witness.Tells
/-! # The theorems -/
namespace MoulinMajority.Strong
theorem unforgeable : Unforgeable := unforgeable_of
theorem unforgeable_from_stock : UnforgeableFromStock := fromStock_of
theorem unforgeable_from_lattices : UnforgeableFromLattices := fromLattices_of
theorem unforgeable_quantum : UnforgeableQuantum := quantum_of
theorem unforgeable_quantum_from_lattices : UnforgeableQuantumFromLattices := quantumLattices_of
theorem solvers_are_algorithms : SolversAreAlgorithms := algorithms_of
theorem simulation : Simulated := simulated
theorem implies_ordinary : Stronger := stronger
theorem count_bounded : Bounded := bounded
theorem release_reached : Reaches := Witness.More.reaches
theorem counts_once : CountsOnce := Witness.More.countsOnce
theorem skips_rejected : SkipsRejected := Witness.More.skipsRejected
theorem controls_in_game : InGame := Witness.More.inGame
end MoulinMajority.Strong
