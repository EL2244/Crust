import Graupel.Adaptive.Refused.Proof
/-! # The top theorems on Graupel under adaptive corruption, when a refused command to reshare counts for nothing -/
namespace Graupel.Adaptive.Refused
theorem no_loss : NoLoss := noLoss
theorem unforgeable : Unforgeable := unforgeable_holds
theorem unforgeable_at_last_message : UnforgeableAtLastMessage := atLastMessage_holds
theorem unforgeable_at_release : UnforgeableAtRelease := atRelease_holds
theorem quantum_unforgeable : QuantumUnforgeable := quantum_holds
theorem quantum_unforgeable_at_last_message : QuantumUnforgeableAtLastMessage := quantumAtLastMessage_holds
theorem quantum_unforgeable_at_release : QuantumUnforgeableAtRelease := quantumAtRelease_holds
end Graupel.Adaptive.Refused
