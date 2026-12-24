import Graupel.Heeded.Proof.Stricter
/-! # The top theorems on Graupel when a refused command to reshare counts for nothing -/
namespace Graupel.Heeded
theorem no_loss : NoLoss := noLoss
theorem unforgeable : Unforgeable := unforgeable_holds
theorem quantum_unforgeable : QuantumUnforgeable := quantum_holds
theorem unforgeable_at_last_message : UnforgeableAtLastMessage := atLastMessage_holds
theorem quantum_unforgeable_at_last_message : QuantumUnforgeableAtLastMessage := quantumAtLastMessage_holds
theorem from_standard : FromStandard := fromStandard_holds
theorem one_more_unforgeable : OneMoreUnforgeable := oneMore_holds
theorem quantum_one_more_unforgeable : QuantumOneMoreUnforgeable := quantumOneMore_holds
theorem strongly_unforgeable_at_last_message : StronglyUnforgeableAtLastMessage := strong_holds
theorem quantum_strongly_unforgeable_at_last_message : QuantumStronglyUnforgeableAtLastMessage := quantumStrong_holds
theorem one_more_from_standard : OneMoreFromStandard := oneMoreFromStandard
theorem strong_from_standard : StrongFromStandard := strongFromStandard
theorem release_transfers : ReleaseTransfers := releaseTransfers
theorem stricter_wins : Stricter := stricter_holds
theorem unforgeable_at_release : UnforgeableAtRelease := atRelease_holds
theorem quantum_unforgeable_at_release : QuantumUnforgeableAtRelease := quantumAtRelease_holds
theorem unforgeable_in_clear : UnforgeableInClear := inClear_holds
theorem one_more_at_release : OneMoreAtRelease := oneMoreAtRelease_holds
theorem quantum_one_more_at_release : QuantumOneMoreAtRelease := quantumOneMoreAtRelease_holds
theorem strong_at_release : StrongAtRelease := strongAtRelease_holds
theorem quantum_strong_at_release : QuantumStrongAtRelease := quantumStrongAtRelease_holds
theorem release_from_standard : ReleaseFromStandard := releaseFromStandard
theorem by_lists : ByLists := byLists
theorem by_points : ByPoints := byPoints
theorem one_more_in_clear : OneMoreInClear := oneMoreInClear
theorem strong_in_clear : StrongInClear := strongInClear
end Graupel.Heeded
