import Graupel.Proof.LastMessage.EndAll
import Graupel.Proof.LastMessage.QuietSign
import Graupel.Proof.LastMessage.Top
open Graupel.LastMessage
/-! # Graupel: the theorems on unforgeability counted at the last message -/
namespace Graupel
theorem Top.unforgeableAtLastMessage : UnforgeableAtLastMessage := classical_of ending silenced
theorem Top.quantumUnforgeableAtLastMessage : QuantumUnforgeableAtLastMessage := quantum_of ending silenced
end Graupel
