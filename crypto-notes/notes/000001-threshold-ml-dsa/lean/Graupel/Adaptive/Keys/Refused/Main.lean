import Graupel.Adaptive.Keys.Refused.Proof
/-! # The top theorems in the clear and after influenced keys, when a command to reshare counts for nothing -/
namespace Graupel.Adaptive
theorem Refused.clear_transfers : Refused.ClearTransfers := Refused.clearTransfers
theorem Refused.unforgeable_in_clear : Refused.InClear := Refused.inClear_holds
theorem Refused.quantum_unforgeable_in_clear : Refused.QuantumInClear := Refused.quantumInClear_holds
namespace After.Refused
theorem transfers : Transfers := transfers_hold
theorem kept : Kept := kept_holds
theorem counts : Counts := counts_hold
theorem unforgeable_after_tampering : Altered := bounds Adaptive.unforgeable_after_tampering
theorem quantum_unforgeable_after_tampering : QuantumAltered := quantumBounds Adaptive.quantum_unforgeable_after_tampering
theorem unforgeable_after_ideal_keygen : AfterIdeal := bounds Adaptive.unforgeable_after_ideal_keygen
theorem quantum_unforgeable_after_ideal_keygen : QuantumAfterIdeal :=
  quantumBounds Adaptive.quantum_unforgeable_after_ideal_keygen
end After.Refused
end Graupel.Adaptive
