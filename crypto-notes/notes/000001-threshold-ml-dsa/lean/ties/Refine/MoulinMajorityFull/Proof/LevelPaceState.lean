import Refine.MoulinMajorityFull.Proof.LevelPaceRun
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
variable {α β γ S : Type} {c c' : ℕ} {I : S → Prop}

def SC (I : S → Prop) (p : StateT S Prg α) (c : ℕ) (Q : α → Prop := fun _ => True) : Prop :=
  ∀ s, I s → Cost (p.run s) c fun r => I r.2 ∧ Q r.1
theorem SC.mono {p : StateT S Prg α} {Q Q' : α → Prop} (h : SC I p c Q) (l : c ≤ c') (u : ∀ a, Q a → Q' a := by intros; trivial) :
    SC I p c' Q' := fun s hs => (h s hs).mono l fun r e => ⟨e.1, u _ e.2⟩
theorem sc_pure {a : α} {Q : α → Prop} (h : Q a) : SC I (pure a : StateT S Prg α) c Q := fun s hs => cost_pure ⟨hs, h⟩
theorem SC.bind {p : StateT S Prg α} {f : α → StateT S Prg β} {Q : α → Prop} {Q' : β → Prop} (h : SC I p c Q)
    (u : ∀ x, Q x → SC I (f x) c' Q') : SC I (p >>= f) (c + c') Q' := fun s hs => by
  rw [StateT.run_bind]
  exact (h s hs).bind fun r e => u r.1 e.2 r.2 e.1
theorem SC.next {p : StateT S Prg α} {f : α → StateT S Prg β} {Q' : β → Prop} {e : ℕ} (h : SC I p c) (u : ∀ x, SC I (f x) c' Q')
    (l : c + c' ≤ e := by omega) : SC I (p >>= f) e Q' := (h.bind fun x _ => u x).mono l
theorem sc_ite {q : Prop} [Decidable q] {p p' : StateT S Prg α} {Q : α → Prop} (h : SC I p c Q) (u : SC I p' c Q) :
    SC I (if q then p else p') c Q := by split_ifs <;> assumption
theorem sc_get : SC I (get : StateT S Prg S) c fun s => I s := fun s hs => cost_pure ⟨hs, hs⟩
theorem sc_set {s' : S} (h : I s') : SC I (set s' : StateT S Prg PUnit) c := fun _ _ => cost_pure ⟨h, trivial⟩
theorem sc_modify {g : S → S} (h : ∀ s, I s → I (g s)) : SC I (modify g : StateT S Prg PUnit) c :=
  fun s hs => cost_pure ⟨h s hs, trivial⟩
theorem sc_lift {p : Prg α} {Q : α → Prop} (h : Cost p c Q) : SC I (StateT.lift p : StateT S Prg α) c Q := fun s hs => by
  rw [StateT.run_lift]
  exact (h.bind (c' := 0) fun a e => cost_pure (Q := fun r : α × S => I r.2 ∧ Q r.1) ⟨hs, e⟩).mono (by omega)
end Refine.MoulinMajorityFull.Level
