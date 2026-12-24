import Graupel.Turns.Request.Proof.Bounds
import Graupel.Turns.Request.Proof.Filed
import Graupel.Turns.Request.Proof.Seeded
/-! # The top theorems on the response on request -/
namespace Graupel.OnRequest
theorem relays : Relays := relays_hold
theorem recalls : Recalls := recalls_hold
theorem transfers : Transfers := transfers_hold
theorem converse : Converse := converse_holds
theorem written_out : WrittenOut := writtenOut_holds
theorem keeps : Keeps := keeps_hold
theorem filed : Filed := filed_holds
theorem unforgeable : Unforgeable := unforgeable_holds
theorem unforgeable_at_locks : UnforgeableAtLocks := atLocks_holds
theorem one_more_unforgeable : OneMoreUnforgeable := oneMore_holds
theorem strongly_unforgeable : StronglyUnforgeable := strong_holds
theorem quantum_unforgeable : QuantumUnforgeable := quantum_holds
theorem quantum_unforgeable_at_locks : QuantumUnforgeableAtLocks := quantumAtLocks_holds
theorem quantum_one_more_unforgeable : QuantumOneMoreUnforgeable := quantumOneMore_holds
theorem quantum_strongly_unforgeable : QuantumStronglyUnforgeable := quantumStrong_holds
theorem at_pass : AtPass := atPass
theorem from_standard_at_pass : PassFromStandard := fromStandard
theorem converse_at_pass : PassConverse := passConverse
theorem at_pass_in_clear : InClear := inClear
theorem seeded_at_pass : Seeded := seeded
theorem seeded_from_standard : SeededFromStandard := seededFromStandard
end Graupel.OnRequest
