import MoulinHelped.Strong.Proof.Algorithm
import MoulinHelped.Strong.Proof.Bounded
import MoulinHelped.Strong.Witness.Proof
import MoulinHelped.Strong.Proof.Alone
/-! # The theorems -/
namespace MoulinHelped.Strong
theorem unforgeable : Unforgeable := unforgeable_of
theorem unforgeable_from_stock : UnforgeableFromStock := fromStock_of
theorem unforgeable_from_lattices : UnforgeableFromLattices := fromLattices_of
theorem unforgeable_quantum : UnforgeableQuantum := quantum_of
theorem unforgeable_quantum_from_lattices : UnforgeableQuantumFromLattices := quantumLattices_of
theorem solvers_are_algorithms : SolversAreAlgorithms := algorithms_of
theorem simulation : Simulated := simulated
theorem implies_ordinary : Stronger := stronger
theorem count_bounded : Bounded := bounded
theorem short_alone : ShortAlone := Witness.More.alone
theorem count_tells : Tells := Fast.Witness.tells
end MoulinHelped.Strong
