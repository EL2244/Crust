import Common.Threshold.Statement.Rounds.Votes
/-! # The budgets of adversaries are met with moves made, and not below: statements -/
noncomputable section
namespace Common.Threshold.Witness
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- The adversary that makes the moves in order. -/
def moves (l : List (Move S)) : Adversary S Unit := fun _ => l.foldr (fun x k => .ask x fun _ => k) (.ret ())
/-- **Each budget counts its own kind of move.** The adversary gives one command to sign, one to coordinate and one message,
corrupts two machines, calls an oracle four times and an ideal resource once. -/
def BudgetsMet : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) [Nonempty τ.Pub] x [Nonempty (RO x)]
  i j r y a (q s h n : ℕ), let A : Adversary S Unit := moves [.oracle x, .step i 0 (.inl (.sign r)), .corrupt j, .oracle x,
    .step i 1 (.inl (.coordinate r)), .ideal none a, .oracle x, .step i 0 (.inr y), .corrupt i, .oracle x]
  (Counted A q s h ↔ 1 ≤ q ∧ 3 ≤ s ∧ 4 ≤ h) ∧ (Rounds.Votes.Spends A s h ↔ 3 ≤ s ∧ 4 ≤ h) ∧ (A.Corrupts n ↔ 2 ≤ n)
/-- Makes n calls and returns the value. -/
def after {α : Type} (v : α) : ℕ → Prog Unit (fun _ => Unit) α | 0 => .ret v | n + 1 => .ask () fun _ => after v n
/-- **The cost of a signature scheme bounds each of its three algorithms.** -/
def CostsMet : Prop := ∀ a b c n : ℕ,
  Costs ⟨Unit, Unit, Unit, after ((), ()) a, fun _ _ => after none b, fun _ _ _ => after True c⟩ n ↔ a ≤ n ∧ b ≤ n ∧ c ≤ n
end Common.Threshold.Witness
