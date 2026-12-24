import MoulinMajority.Threshold.Relay.Refused.Proof
/-! # The theorems on the scheme with an honest coordinator, in the model that bears all corrupt parties -/
namespace MoulinMajority.Threshold.Relay.Refused
theorem unforgeable_coordinated : UnforgeableCoordinated := Proof.unforgeableCoordinated
theorem unforgeable_coordinated_quantum : UnforgeableCoordinatedQuantum := Proof.coordinatedQuantum
end MoulinMajority.Threshold.Relay.Refused
