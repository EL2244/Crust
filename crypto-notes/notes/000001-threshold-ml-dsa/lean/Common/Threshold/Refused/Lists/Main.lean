import Common.Threshold.Refused.Lists.Proof
/-! # Lists and votes when a refused command to reshare counts for nothing: the theorems -/
namespace Common.Threshold.Refused.Lists.Main
theorem list : ListUnforgeable := Proof.list
theorem votes : VotesUnforgeable := Proof.votes
theorem votes_on_relay : VotesOnRelay := Proof.relay
end Common.Threshold.Refused.Lists.Main
