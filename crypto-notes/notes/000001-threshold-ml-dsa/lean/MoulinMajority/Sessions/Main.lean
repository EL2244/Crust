import MoulinMajority.Sessions.Proof.Quantum
import MoulinMajority.Sessions.Proof.Shape
import MoulinMajority.Sessions.Witness
/-! # The theorems on the protocol in sessions -/
namespace MoulinMajority.Sessions
theorem in_our_game : ToGame := toGame_holds
theorem same_replies : SameReplies := sameReplies
theorem unforgeable : Unforgeable := Forms.unforgeable
theorem unforgeable_quantum : AgainstQuantum := againstQuantum
theorem unforgeable_guarded : UnforgeableGuarded := Forms.guarded
theorem unforgeable_sealed : UnforgeableSealed := Forms.sealed
theorem unforgeable_padded : UnforgeablePadded := Forms.padded
theorem unforgeable_guarded_quantum : UnforgeableGuardedQuantum := Forms.guardedQuantum
theorem unforgeable_sealed_quantum : UnforgeableSealedQuantum := Forms.sealedQuantum
theorem counted : Counted := Forms.counted
theorem forger_is_algorithm : ForgerIsAlgorithm := Forms.algorithm
theorem one_good_party : OneGoodParty := Forms.oneGoodParty
theorem bears_hits : BearsHits := Forms.bearsHits
theorem key_is_given : KeyIsGiven := keyIsGiven
theorem overlap_counts : Overlaps := overlaps
end MoulinMajority.Sessions
