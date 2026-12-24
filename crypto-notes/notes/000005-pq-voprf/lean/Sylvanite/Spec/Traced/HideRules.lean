import Sylvanite.Spec.Lemmas.Traced.More
/-! Traces in which a hash call shows only the length of its string. -/
open Aeneas Aeneas.Std Result

namespace Sylvanite.Leak

def blur : Ev → Ev
  | .hash m => .see [m.length]
  | e => e

def hide (t : Trace) : Trace := t.map blur

def Hd (t u : Trace) : Prop := hide t = u

theorem Tr.loop_nil {α β : Type} {body : α → Result (ControlFlow α β)} (bt : α → Trace) {x}
    (h : ¬ ∃ y, Std.loop body x = ok y) : Tr.loop body bt x = [] := by
  unfold Tr.loop Tr.after; split
  · rename_i t ht
    obtain ⟨xs, hx⟩ := Iter.of_ok (Result.match.isOk.1 ht)
    refine (h ?_).elim
    suffices ∀ s : α × Trace, ∀ xs t, Iter _ s xs t → ∃ xs y, Iter body s.1 xs y from
      have ⟨_, y, i⟩ := this _ _ _ hx; ⟨y, i.loop⟩
    intro s xs t hx
    induction hx with
    | done e =>
      obtain ⟨r, e', e⟩ := bind_eq_ok e
      cases r <;> cases Result.ok_injective e
      exact ⟨_, _, .done e'⟩
    | cont e _ ih =>
      obtain ⟨r, e', e⟩ := bind_eq_ok e
      cases r <;> cases Result.ok_injective e
      obtain ⟨_, _, i⟩ := ih
      exact ⟨_, _, .cont e' i⟩
  · rfl

end Sylvanite.Leak
