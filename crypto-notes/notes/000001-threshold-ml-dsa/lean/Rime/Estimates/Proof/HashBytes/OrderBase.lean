import Rime.Estimates.Proof.HashBytes.Plan
noncomputable section
namespace Rime.Estimates.Whole
open Classical Finset Function Shared.Games Common Rime.Estimates.Encoding
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {good : Q → Prop} {rare : (x : Q) → R x → Prop}

theorem proper_mono {p : Prog Q R α} {P P' : α → Prop} (h : Proper good rare p P) (e : ∀ a, P a → P' a) :
    Proper good rare p P' := by
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => (h.2 r).imp_right (ih r)⟩
theorem proper_bind {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {P' : β → Prop} (h : Proper good rare p P)
    (h' : ∀ a, P a → Proper good rare (f a) P') : Proper good rare (p >>= f) P' := by
  show Proper good rare (p.bind f) P'
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => (h.2 r).imp_right (ih r)⟩
theorem proper_pure {a : α} {P : α → Prop} (h : P a) : Proper good rare (pure a) P := h
theorem proper_map {p : Prog Q R α} {f : α → β} {P : β → Prop} (h : Proper good rare p fun a => P (f a)) :
    Proper good rare (f <$> p) P := proper_bind (f := fun a => pure (f a)) h fun _ e => e
theorem proper_call {x : Q} {P : R x → Prop} (h : good x) (h' : ∀ r, rare x r ∨ P r) : Proper good rare (call x) P := ⟨h, h'⟩
theorem proper_sample (p : PMF α) : Proper good rare (sample p) fun _ => True := fun _ _ => trivial
theorem proper_ite {p p' : Prog Q R α} {b : Prop} {d : Decidable b} {P : α → Prop} (h : b → Proper good rare p P)
    (h' : ¬ b → Proper good rare p' P) : Proper good rare (@ite _ b d p p') P := by
  split_ifs with e
  · exact h e
  · exact h' e
theorem proper_elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} {P : α → Prop} (h : o = none → Proper good rare p P)
    (h' : ∀ b, o = some b → Proper good rare (f b) P) : Proper good rare (o.elim p f) P := by
  cases o
  · exact h rfl
  · exact h' _ rfl
theorem proper_each {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ i, Proper good rare (f i) (P i)) :
    Proper good rare (each n f) fun v => ∀ i, P i (v i) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact proper_bind (h 0) fun a ha => proper_bind (ih fun i => h i.succ) fun v hv => Fin.cases ha hv
theorem proper_via {good' : Q' → Prop} {rare' : (x : Q') → R' x → Prop} {r : (x : Q) → Prog Q' R' (R x)}
    (hr : ∀ x, good x → Proper good' rare' (r x) fun a => ¬ rare x a) {p : Prog Q R α} {P : α → Prop}
    (h : Proper good rare p P) : Proper good' rare' (p.via r) P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact proper_bind (hr x h.1) fun a ha => ih a ((h.2 a).resolve_left ha)

end Rime.Estimates.Whole
