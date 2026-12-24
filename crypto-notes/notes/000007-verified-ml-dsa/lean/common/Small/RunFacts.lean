import Small.Run
/-! The relation against runs under a bound on steps. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang

variable {c : Call} {O : Oracle} {s : State} {l l' : Events}
theorem Call.run_move (n : Nat) : c.run (m := Id) O (n + 1) s =
    if s.ip = c.P.back then c.last s else match c.move O s with
      | some (l, t) => l ++ Id.run (c.run (m := Id) O n t)
      | none => [.fault] := by
  rw [Call.run]
  unfold Call.move
  split
  · rfl
  · generalize (c.P.shell.drop 1).idxOf? s.ip = x
    generalize c.I.hooks.lookup (s.ip - c.P.code) = y
    match x, y with
    | some k, _ => dsimp only; cases c.out (k + 1) s <;> rfl
    | none, none => dsimp only; cases c.step s <;> rfl
    | none, some (d, k) =>
      dsimp only
      split
      · generalize (c.hash (m := Id) O d k s).run = z; cases z <;> rfl
      · cases c.step s <;> rfl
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
/-- **A run without fault under a bound is a run.** -/
theorem Call.runs_of_run (n : Nat) : ∀ s, Ev.fault ∉ Id.run (c.run (m := Id) O n s) → c.Runs O s (Id.run (c.run (m := Id) O n s)) := by
  induction n with
  | zero => exact fun s h => absurd List.mem_cons_self h
  | succ n ih =>
    intro s h
    unfold Id.run at h ⊢
    rw [Call.run_move] at h ⊢
    split
    · next a => exact .back a
    · next a =>
      rw [if_neg a] at h
      split
      · next e => rw [e] at h; exact .step a e (ih _ fun m => h (List.mem_append_right _ m))
      · next e => exact .stuck a e
end Small
