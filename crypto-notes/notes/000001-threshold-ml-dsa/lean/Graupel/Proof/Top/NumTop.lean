import Graupel.Proof.Top.NumQuantum
import Graupel.Proof.Top.NumThrough
/-! # Graupel: unforgeability from the three hops above the game on single attempts -/
namespace Graupel
theorem unforgeable_of (ou : Outer .opened) (mu : Mus .opened) (mi : Mirrors) : Unforgeable := joined ou mu mi through ranged
theorem quantumUnforgeable_of (ou : Outer .opened) (mu : Mus .opened) (mi : Mirrors) : QuantumUnforgeable :=
  quantum_joined ou mu mi through ranged
end Graupel
