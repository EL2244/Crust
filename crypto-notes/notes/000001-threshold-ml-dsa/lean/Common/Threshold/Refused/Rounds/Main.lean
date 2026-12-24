import Common.Threshold.Refused.Rounds.Proof
/-! # Commands to reshare in runs of other coordinators: the top theorems -/
namespace Common.Threshold.Refused.Rounds
theorem exact : Exact := Proof.exact
theorem safe : Safe := Proof.safe
theorem met : Met := Proof.met
theorem votes_over_mldsa : VotesMldsa := Proof.votesMldsa
theorem charges_over_mldsa : ChargesMldsa := Proof.chargesMldsa
end Common.Threshold.Refused.Rounds
