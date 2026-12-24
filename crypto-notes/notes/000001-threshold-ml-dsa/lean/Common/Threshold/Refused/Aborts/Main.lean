import Common.Threshold.Refused.Aborts.Proof
/-! # Robustness and blame on logs with voided commands: the top theorems -/
namespace Common.Threshold.Refused.Aborts
theorem on_relay : OnRelay := Proof.onRelay
theorem stricter : Stricter := Proof.stricter
theorem gains : Gains := Proof.gains
theorem votes : Votes := Proof.votes
theorem met : Met := Proof.met
theorem mldsa_votes : MldsaVotes := Proof.mldsaVotes
end Common.Threshold.Refused.Aborts
