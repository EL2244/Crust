import Common.Threshold.Refused.Controls.Proof
/-! # The controls for the other parts of the two conditions -/
namespace Common.Threshold.Refused.Witness
theorem needs_corruption_rule : NeedsCorruptionRule := needsCorruptionRule
theorem needs_unread_rule : NeedsDeafRule := needsDeafRule
theorem needs_kept_resource : NeedsSharedKept := needsSharedKept
end Common.Threshold.Refused.Witness
