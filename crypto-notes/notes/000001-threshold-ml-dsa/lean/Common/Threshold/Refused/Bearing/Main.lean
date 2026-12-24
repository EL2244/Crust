import Common.Threshold.Refused.Bearing.Witness
/-! # The top theorems on the model that bears all corrupt parties -/
namespace Common.Threshold.Refused
theorem bearing_plain : BearingPlain := Proof.bearingPlain
theorem bearing_won : Witness.BearingWon := Witness.bearingWon
theorem bearing_needs_proof : Witness.BearingNeedsProof := Witness.bearingNeedsProof
end Common.Threshold.Refused
