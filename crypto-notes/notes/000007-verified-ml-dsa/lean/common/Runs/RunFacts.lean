import Runs.Run
/-! Runs are unique. -/
namespace MlDsa.Processor
open Lang

variable {c : Call} {O : Oracle} {s : State} {l l' : Events}
/-- **A state has at most one run.** -/
theorem Call.Runs.unique (h : c.Runs O s l) (h' : c.Runs O s l') : l = l' := by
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
end MlDsa.Processor
