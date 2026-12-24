import Runs.PermStmt
/-! Runs over the permutation are unique. -/
namespace MlDsa.Processor.Ends
open Classical Lang
section
variable {c : Processor.Call} {k : Nat} {π : Sponge.St → Sponge.St} {s : Processor.State} {l l' : Events}
/-- **A state has at most one run.** -/
theorem unique (h : c.RunsOn k π s l) (h' : c.RunsOn k π s l') : l = l' := by
  induction h generalizing l' with
  | back a => cases h' <;> first | rfl | contradiction
  | stuck a b =>
    cases h' with
    | back => contradiction
    | stuck => rfl
    | step _ e => rw [b] at e; cases e
  | step a b _ ih =>
    cases h' with
    | back => contradiction
    | stuck _ e => rw [b] at e; cases e
    | step _ e r => rw [b] at e; cases e; rw [ih r]
end
theorem result_of {c : Processor.Call} {k π s l} (h : c.RunsOn k π s l) : c.resultOn k π s = l := by
  rw [Call.resultOn, dif_pos ⟨_, h⟩]
  exact unique (choose_spec (⟨_, h⟩ : ∃ l, c.RunsOn k π s l)) h
end MlDsa.Processor.Ends
