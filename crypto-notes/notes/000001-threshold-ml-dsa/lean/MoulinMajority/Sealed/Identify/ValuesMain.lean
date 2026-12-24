import MoulinMajority.Sealed.Identify.Proof.ValuesWalk
import MoulinMajority.Sealed.Identify.Proof.Lined
import MoulinMajority.Sealed.Identify.Proof.Carry
import MoulinMajority.Sealed.Identify.Witness.SpareStatement
/-! # The theorems on timely parties -/
namespace MoulinMajority.Sealed.Identify
open Classical Common Common.Threshold
theorem late_with_cause : LateWithCause := Sure.lateWithCause
theorem timely_sets_bounded : TimelySetsBounded := Sure.timelySets linedBelow carries
theorem late_figures : LateFigures := Sure.lateFigures
theorem spareable : Spareable := fun G V D a r j hj x s => by
  have all {α β : Type} (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) (f : α → β) (P : β → Prop) (h : ∀ y, P (f y)) : Leaves P (f <$> p) := by
    induction p with
    | ret y => exact h y
    | draw p k ih => exact ih
    | ask y k ih => exact ih
  unfold calm; dsimp only
  split_ifs
  swap; · exact ⟨hj, trivial⟩
  refine ⟨all _ _ _ fun _ => hj, Law.calls_map.2 ?_⟩
  have (n : ℕ) (e : Fin n → Party G) : Law.Calls (fun z => decide (∃ y, z = .step j 0 (.inr y))) (each n fun i => Sealed.tell D (e i) 1 (.inl (.sign r))) 0 := by
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨by simp, fun _ => Law.calls_map.2 (by rw [Nat.zero_sub]; exact ih fun i => e i.succ)⟩
  exact this _ id
end MoulinMajority.Sealed.Identify
