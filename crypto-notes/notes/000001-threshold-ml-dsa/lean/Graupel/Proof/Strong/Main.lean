import Graupel.Proof.Strong.Top
/-! # Graupel: the theorems on strong unforgeability at the last message -/
namespace Graupel
theorem Top.stronglyUnforgeableAtLastMessage : StronglyUnforgeableAtLastMessage := Marked.both_claims.1
theorem Top.quantumStronglyUnforgeableAtLastMessage : QuantumStronglyUnforgeableAtLastMessage := Marked.both_claims.2
end Graupel
