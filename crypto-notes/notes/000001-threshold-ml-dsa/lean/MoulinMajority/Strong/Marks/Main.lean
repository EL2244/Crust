import MoulinMajority.Strong.Marks.Proof.Forms
/-! # The theorems -/
namespace MoulinMajority.Strong.Marks
theorem unforgeable : Unforgeable := unforgeable_of
theorem unforgeable_from_stock : UnforgeableFromStock := fromStock_of
theorem unforgeable_from_lattices : UnforgeableFromLattices := fromLattices_of
theorem unforgeable_quantum : UnforgeableQuantum := quantum_of
theorem unforgeable_quantum_from_lattices : UnforgeableQuantumFromLattices := quantumLattices_of
theorem simulation : Simulated := simulated
theorem ideal_bound : IdealClassical ∧ IdealQuantum := ⟨idealClassical, idealQuantum⟩
theorem implies_ordinary : Stronger := stronger
end MoulinMajority.Strong.Marks
