import Common.Threshold.Refused.Witness.Swap
/-! # The witness and the controls for refused commands to reshare -/
namespace Common.Threshold.Refused.Witness
theorem won_after_refusal : Won := won
theorem forecast_reads_log : Forecast := forecast
theorem needs_kept_state : NeedsKept := needsKept
theorem needs_public_refusal : NeedsPublic := needsPublic
theorem needs_monotone_rules : NeedsRules := needsRules
theorem swap_won : SwapWon := swapWon
theorem needs_unread_command : NeedsDeaf := needsDeaf
end Common.Threshold.Refused.Witness
