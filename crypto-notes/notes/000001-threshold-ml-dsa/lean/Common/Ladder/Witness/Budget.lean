import Common.Ladder.Statement.Stock
/-! # The budget of a forger with chosen messages is met with moves made, and not below -/
noncomputable section
namespace Common.Ladder.Witness
/-- Two calls of the hash, one call of a further oracle and three requests for a signature, after a draw. -/
def busy : Chosen (Z := Unit) (V := fun _ => Bool) := fun _ => .draw (unif Bool) fun _ =>
  .ask (.inl (.inl [])) fun _ => .ask (.inr []) fun _ => .ask (.inl (.inr ())) fun _ => .ask (.inr [0]) fun _ =>
  .ask (.inl (.inl [0])) fun _ => .ask (.inr [1]) fun _ => .ret ([], ⟨[], 0, fun _ => false⟩)
/-- The forger meets the counts from two and three on. In the random oracle worlds a call of the hash is one marked call. -/
def BudgetMet : Prop := (∀ qh qs, busy.Counts qh qs ↔ 2 ≤ qh ∧ 3 ≤ qs) ∧
  (∀ y k, (World.rom.hash y).Calls (fun _ => true) k ↔ 1 ≤ k) ∧ ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) y k,
    ((World.romWith ν).hash y).Calls Sum.isLeft k ↔ 1 ≤ k
theorem budgetMet : BudgetMet := by
  refine ⟨fun qh qs => ?_, fun y k => ?_, fun _ _ ν y k => ?_⟩
  · simp [Chosen.Counts, busy, Prog.Calls]; omega
  · exact and_iff_left fun _ => trivial
  · exact and_iff_left fun _ => trivial
end Common.Ladder.Witness
