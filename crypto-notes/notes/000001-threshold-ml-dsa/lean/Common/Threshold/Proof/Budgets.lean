import Common.Threshold.Statement.Budgets
/-! # The budgets of adversaries are met with moves made, and not below: proofs -/
namespace Common.Threshold.Witness
theorem budgets_met : BudgetsMet := fun _ _ _ _ _ _ _ _ _ _ _ _ q s h n => by
  simp [Counted, Rounds.Votes.Spends, Adversary.Corrupts, moves, Prog.Calls, Move.isSign, Move.isStep, Move.isOracle]
  omega
theorem calls_after {α : Type} (v : α) (k n : ℕ) : (after v k).Calls (fun _ => true) n ↔ k ≤ n := by
  induction k generalizing n with
  | zero => simp [after, Prog.Calls]
  | succ k ih => simp [after, Prog.Calls, ih]; omega
theorem costs_met : CostsMet := fun a b c n => by simp [Costs, calls_after]
end Common.Threshold.Witness
