import Common.Threshold.Proof.Blame
/-! # What local blame protects

A blame by the honest coordinator of the list of votes shows that the party was corrupt, had not approved the request by
the time of the blame, or gave up. With nobody corrupt, a tick before any approval makes it blame every signer and give
up, in a run that counts neither as stalled nor as unexplained. The goal of framing can be won: a coordinator that blames a fixed party frames it once that party has approved. So can the goal of
slander: a judge that accepts every proof is shown one against a party that was never corrupt. -/
namespace Common.Threshold.Witness
theorem early_tick_blames_unapproved : EarlyTickBlames := early_tick_blames
theorem early_abort_is_not_counted : EarlyTickAborts := early_tick_aborts
theorem scapegoat_frames_approver : ScapegoatFrames := scapegoat_frames
theorem credulous_judge_is_slandered : CredulousJudgeLoses := credulous_judge_loses
end Common.Threshold.Witness
