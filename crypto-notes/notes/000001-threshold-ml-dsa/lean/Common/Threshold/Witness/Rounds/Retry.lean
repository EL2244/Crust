import Common.Threshold.Proof.Rounds.RetryFrost
/-! # Blame gives robustness: the theorems -/
namespace Common.Threshold.Rounds
theorem blame_gives_robustness : RetryRobust := retry_robust
theorem some_session_to_last : EverToLast := ever_to_last
theorem blame_gives_robustness_sum : RetryRobustSum := retry_robust_sum
theorem retries_count_rounds : RetryRounds := retry_rounds
theorem moved_away_fits_retries : MovedAwayFits := movedAway_fits
theorem frost_retries : FrostRetries := Frost.retries
theorem retry_sum_premises_met : SumPremisesMet := Frost.sumPremises
end Common.Threshold.Rounds
