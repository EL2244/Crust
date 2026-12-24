import Graupel.Reshare.Refused.Proof.Joins
/-! # The top theorems on Graupel across resharing, when a refused request to reshare counts for nothing -/
namespace Graupel.Reshare.Refused.Main
theorem foretold : Foretold := Refused.foretold
theorem left : Left := Refused.left
theorem transfers : Transfers := Refused.transfers
theorem unforgeable : Unforgeable := Refused.unforgeable
theorem quantum_unforgeable : QuantumUnforgeable := Refused.quantumUnforgeable
theorem unforgeable_at_last_message : UnforgeableAtLastMessage := Refused.atLastMessage
theorem quantum_unforgeable_at_last_message : QuantumUnforgeableAtLastMessage := Refused.quantumAtLastMessage
theorem unforgeable_at_release : UnforgeableAtRelease := Refused.atRelease
theorem quantum_unforgeable_at_release : QuantumUnforgeableAtRelease := Refused.quantumAtRelease
theorem by_points : ByPoints := Refused.byPoints
theorem quantum_by_points : QuantumByPoints := Refused.quantumByPoints
theorem transfers_after_ideal_keygen : Generated.Transfers := Generated.transfers
theorem left_after_ideal_keygen : Generated.Left := Generated.left
theorem unforgeable_after_ideal_keygen : Generated.Unforgeable := Generated.unforgeable
theorem quantum_unforgeable_after_ideal_keygen : Generated.QuantumUnforgeable := Generated.quantumUnforgeable
theorem by_points_after_ideal_keygen : Generated.ByPoints := Generated.byPoints
theorem quantum_by_points_after_ideal_keygen : Generated.QuantumByPoints := Generated.quantumByPoints
theorem after_all_rounds : Joins.Unforgeable := Joins.unforgeable
end Graupel.Reshare.Refused.Main
