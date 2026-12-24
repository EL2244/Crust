import Common.Threshold.Proof.Budgets
/-! # The budgets of adversaries are met with moves made, and not below -/
namespace Common.Threshold.Witness
theorem budgets_count_their_moves : BudgetsMet := budgets_met
theorem costs_bound_each_algorithm : CostsMet := costs_met
end Common.Threshold.Witness
