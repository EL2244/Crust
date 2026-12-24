import MoulinHelped.Threshold.Proof.RelayQuantum
/-! # The theorems on the scheme with an honest coordinator -/
namespace MoulinHelped.Threshold
theorem relay_reaches : RelayReaches := relayReaches
theorem unforgeable_coordinated : UnforgeableCoordinated := unforgeableCoordinated
theorem unforgeable_coordinated_quantum : UnforgeableCoordinatedQuantum := coordinatedQuantum
theorem coordinated_forger_is_algorithm : CoordinatedForgerIsAlgorithm := coordinatedAlgorithm
end MoulinHelped.Threshold
