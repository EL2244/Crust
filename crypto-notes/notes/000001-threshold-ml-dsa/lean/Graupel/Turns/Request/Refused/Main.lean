import Graupel.Turns.Request.Refused.Proof
/-! # The top theorems on Graupel on request, when a refused command to reshare counts for nothing -/
namespace Graupel.OnRequest.Refused
theorem transfers : Transfers := transfers_hold
theorem no_loss : NoLoss := noLoss
theorem won : Won := won_holds
theorem unforgeable : Unforgeable := unforgeable_holds
theorem unforgeable_at_locks : UnforgeableAtLocks := atLocks_holds
theorem one_more_unforgeable : OneMoreUnforgeable := oneMore_holds
theorem strongly_unforgeable : StronglyUnforgeable := strong_holds
theorem quantum_unforgeable : QuantumUnforgeable := quantum_holds
theorem quantum_unforgeable_at_locks : QuantumUnforgeableAtLocks := quantumAtLocks_holds
theorem quantum_one_more_unforgeable : QuantumOneMoreUnforgeable := quantumOneMore_holds
theorem quantum_strongly_unforgeable : QuantumStronglyUnforgeable := quantumStrong_holds
theorem at_pass : AtPass := atPass_holds
end Graupel.OnRequest.Refused
