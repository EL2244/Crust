import Rust.Std.Spec
/-! # What holds of a call, if it returns -/
namespace Refine.Frazil.Chained
open Aeneas Aeneas.Std Aeneas.Std.WP Result

/-- P holds of what the call returns, if it returns. -/
def If {α : Type} (m : Result α) (P : α → Prop) : Prop := ∀ r, m = ok r → P r
namespace If
variable {α β γ δ : Type} {m : Result α} {k : α → Result β} {P P' : α → Prop} {Q : β → Prop}
theorem of (c : m ⦃ P ⦄) : If m P := fun r e => by rw [e] at c; exact (spec_ok r).1 c
theorem done {x : α} (h : P x) : If (ok x) P := .of ((spec_ok x).2 h)
theorem bind (h : ∀ a, m = ok a → If (k a) Q) : If (m >>= k) Q := fun r e => by
  induction m using Result.cases with
  | ret a => exact h a rfl r (by simpa using e)
  | div => simp at e
  | vis => simp at e
theorem skip (h : ∀ a, If (k a) Q) : If (m >>= k) Q := bind fun a _ => h a
theorem next (a : If m P) (h : ∀ x, P x → If (k x) Q) : If (m >>= k) Q := bind fun x e => h x (a x e)
theorem pair {x : α × γ} {k : α → γ → Result β} (h : ∀ a b, x = (a, b) → If (k a b) Q) : If (Std.uncurry k x) Q := h x.1 x.2 rfl
theorem pairs {x : α × γ} {f : α → γ → Result δ} {g : δ → Result β} (h : ∀ a b, x = (a, b) → If (f a b >>= g) Q) : If (Std.uncurry f x >>= g) Q :=
  h x.1 x.2 rfl
theorem assoc {f : α → Result γ} {g : γ → Result β} (h : If (m >>= fun a => f a >>= g) Q) : If ((m >>= f) >>= g) Q := by rwa [bind_assoc]
theorem first {a : α} (h : If (k a) Q) : If (ok a >>= k) Q := (done (P := (· = a)) rfl).next fun _ e => e ▸ h
theorem branch {c : Prop} [Decidable c] {x y : Result α} (h : c → If (x >>= k) Q) (h' : ¬ c → If (y >>= k) Q) : If ((if c then x else y) >>= k) Q := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem cases (h : ∀ K, K = k → If (m >>= K) Q) : If (m >>= k) Q := h k rfl
theorem mono (a : If m P) (h : ∀ x, P x → P' x) : If m P' := fun r e => h r (a r e)
/-- A loop keeps I, and what it returns meets post. -/
theorem loop (body : α → Result (ControlFlow α β)) (I : α → Prop) (post : β → Prop)
    (hs : ∀ s, I s → If (body s) fun r => match r with | .cont s' => I s' | .done y => post y) (s : α) (h0 : I s) :
    If (loop body s) post := fun y e => by
  have : ∀ s, I s ∧ Std.loop body s = ok y → dspec (Std.loop body s) post := by
    refine loop.fixpoint_induct body (fun L => ∀ s, I s ∧ Std.loop body s = ok y → dspec (L s) post)
      (Lean.Order.admissible_pi_apply (fun s x => I s ∧ Std.loop body s = ok y → dspec x post) fun s =>
        Lean.Order.admissible_pi _ fun _ => dspec_admissible _) fun L ih s ⟨hs', e⟩ => ?_
    rw [loop.eq_def] at e
    beta_reduce
    induction c : body s using Result.cases with
    | ret r =>
      rw [c, bind_ok] at e
      have := hs s hs' r c
      rw [bind_ok]
      cases r with
      | cont x => exact ih x ⟨this, e⟩
      | done x => exact .ret this
    | div => simp [c] at e
    | vis => simp [c] at e
  have := this s ⟨h0, e⟩
  rwa [e, dspec_ok] at this
theorem fails {e} : If (fail e) P := fun _ h => by simp at h
theorem out (a : If m P) {r} (e : m = ok r) : P r := a r e
theorem intro (h : ∀ r, m = ok r → P r) : If m P := h
end If
attribute [irreducible] If
theorem ok_eq {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := (If.done (P := (a = ·)) rfl).out h

end Refine.Frazil.Chained
