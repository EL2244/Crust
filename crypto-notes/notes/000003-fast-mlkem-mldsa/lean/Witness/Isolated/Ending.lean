import Witness.Isolated.Handlers
/-! # A routine that only the end of an interrupted run refuses -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Ending
open Isa Isa.Core Isa.X86 Executions Handlers
open Stack hiding arm intel ev

/-- The candidate for the last state is that of the run without handlers, if the rule for the empty trace admits it. -/
instance {env g fixed top u h s tr} {φ : State → Prop} [a : ∀ r : Later s, Shown (φ r.state)] : Shown (∃ t, Interrupted env g fixed top u h s t tr ∧ φ t) :=
  match k : run env tr.length u s with
  | none => .never
  | some r =>
    have leap : Shown (∀ u h s, Interrupted env g fixed top u h s r.1 []) := by first | exact ⟨true, fun _ _ _ _ => .done⟩ | exact .never
    have rest : Shown (∃ _ : State, (leap.test = true → Interrupted env g fixed top u h s r.1 tr) ∧ True) :=
      interrupted (I := fun u h s _ tr => leap.test = true → Interrupted env g fixed top u h s r.1 tr) (area g top) (fun t => leap.sound t ..)
        (fun x a b c z t => @Interrupted.step env g fixed top _ _ _ _ _ _ _ x a b c (z t)) fun _ _ _ m => ite_eq_right (not_exposed m)
    ⟨leap.test && rest.test && (a ⟨r.1, .of k⟩).test, fun z => by
      simp only [Bool.and_eq_true] at z
      obtain ⟨_, i, -⟩ := rest.sound z.1.2
      exact ⟨_, i z.1.1, (a ⟨r.1, .of k⟩).sound z.2⟩⟩

noncomputable instance {env g fixed u s} : Shown (Undisturbed env g fixed u s) := by delta Undisturbed; dsimp only; infer_instance

/-- Loads a word that a handler may have overwritten. -/
theorem waits : ¬Calm true [lower 16, Stack.arm (.st 8 1 (.off 32 0)), raise 16, lower 16, Stack.arm (.ld 8 false true 2 (.off 32 0))] := Handlers.waits

end PQ.Isolated.Ending
