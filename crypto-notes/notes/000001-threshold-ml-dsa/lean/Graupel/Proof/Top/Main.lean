import Graupel.Proof.Top.MirTop
import Graupel.Proof.Top.NumTop
import Graupel.Proof.Top.OutAll
import Graupel.Proof.Top.OutMu
/-! # Graupel: the theorems on unforgeability -/
namespace Graupel
theorem Top.unforgeable : Unforgeable := unforgeable_of (outer _) (mus _) mirrors
theorem Top.quantumUnforgeable : QuantumUnforgeable := quantumUnforgeable_of (outer _) (mus _) mirrors
end Graupel
