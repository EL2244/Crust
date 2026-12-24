import Common.Threshold.Proof.Rounds.Records
import Common.Threshold.Proof.Rounds.RecordsKeys
import Common.Threshold.Proof.Rounds.RecordsOpen
/-! # The goals in rounds decide written records, and the cheaters keep their moves -/
namespace Common.Threshold.Rounds.Witness
theorem forged_replies_count : Records.Forged := Records.forged_counts
theorem lateness_is_forgiven : Records.Forgiven := Records.forgiven
theorem slow_party_counts : Records.Slow := Records.slow
theorem later_sessions_count : Records.Later := Records.later
theorem serving_has_no_finding : Records.Served := Records.served
theorem keys_are_whole : Records.Whole := Records.whole
theorem served_after_reads_the_key : Records.After := Records.after
theorem adoption_reads_the_name : Records.Adopted := Records.adopted
theorem own_move_excuses_nobody : Records.Moved := Records.moved
theorem task_binds_commands : Records.Fitting := Records.fitting
theorem cheaters_keep_powers : Records.Powers := Records.powers
theorem claims_bound_by_name : Records.Unanswered := Records.unanswered
theorem goals_bring_their_need : Records.OwnNeed := Records.own_need
theorem held_request_stays_open : Records.StaysOpen := Records.stays_open
end Common.Threshold.Rounds.Witness
