import MoulinUnaided.Proof.Active.EngineRuns
/-! # Programs whose calls are good, on answers that can occur -/
noncomputable section
namespace MoulinUnaided.Active.Keyed
open Common
variable {Q Q' σ α β ι : Type} {R : Q → Type} {R' : Q' → Type}
/-- Each call meets `ok` and the result meets `P`, as long as the answers meet `may`. -/
def Fine (ok : Q → Prop) (may : (x : Q) → R x → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Fine ok may P (k b)
  | .ask x k => ok x ∧ ∀ r, may x r → Fine ok may P (k r)
abbrev any : (x : Q) → R x → Prop := fun _ _ => True
variable {ok : Q → Prop} {may : (x : Q) → R x → Prop} {ok' : Q' → Prop} {may' : (x : Q') → R' x → Prop} {P P₂ : α → Prop} {P' : β → Prop}
namespace Fine
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Fine ok may P p) (hf : ∀ a, P a → Fine ok may P' (f a)) : Fine ok may P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact ⟨h.1, fun r m => ih r (h.2 r m)⟩
theorem mono {p : Prog Q R α} (h : Fine ok may P p) (i : ∀ a, P a → P₂ a) : Fine ok may P₂ p := by
  induction p with
  | ret a => exact i a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact ⟨h.1, fun r m => ih r (h.2 r m)⟩
theorem map {p : Prog Q R α} {f : α → β} (h : Fine ok may (fun a => P' (f a)) p) : Fine ok may P' (f <$> p) := h.bind fun _ => id
theorem via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, ok x → Fine ok' may' (may x) (g x)) {p : Prog Q R α} (h : Fine ok may P p) :
    Fine ok' may' P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih => exact (hg x h.1).bind fun r m => ih r (h.2 r m)
theorem serve {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop}
    (hk : ∀ x s, ok x → I s → Fine ok' may' (fun r => may x r.1 ∧ I r.2) (k x s)) {p : Prog Q R α} (h : Fine ok may P p) {s} (i : I s) :
    Fine ok' may' (fun r => P r.1 ∧ I r.2) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact ⟨h, i⟩
  | draw _ _ ih => exact fun b => ih b (h b) i
  | ask x _ ih => exact (hk x s h.1 i).bind fun r m => ih r.1 (h.2 r.1 m.1) m.2
theorem all (h : ∀ x, ok x) (p : Prog Q R α) : Fine ok may (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact ih
  | ask x _ ih => exact ⟨h x, fun r _ => ih r⟩
theorem leaves {p : Prog Q R α} (h : Fine ok may P p) (l : Leaves P₂ p) : Fine ok may (fun a => P a ∧ P₂ a) p := by
  induction p with
  | ret a => exact ⟨h, l⟩
  | draw _ _ ih => exact fun b => ih b (h b) (l b)
  | ask _ _ ih => exact ⟨h.1, fun r m => ih r (h.2 r m) (l r)⟩
theorem ends {p : Prog Q R α} (h : Fine ok any P p) : Leaves P p := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun r => ih r (h.2 r trivial)
theorem calls {o : Q → Bool} {p : Prog Q R α} (h : p.Calls o 0) (i : ∀ x, o x = false → ok x) : Fine ok may (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih =>
    have e : o x = false := by have := h.1; cases e : o x <;> simp_all
    exact ⟨i x e, fun r _ => ih r (by simpa [e] using h.2 r)⟩
theorem mapM {f : ι → Prog Q R β} {l : List ι} (h : ∀ j ∈ l, Fine ok may (fun _ => True) (f j)) : Fine ok may (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons j l ih =>
    rw [List.mapM_cons]
    exact (h j (.head _)).bind fun _ _ => (ih fun k m => h k (.tail _ m)).bind fun _ _ => trivial
theorem ite {c : Prop} {i : Decidable c} {p q : Prog Q R α} (h : c → Fine ok may P p) (h' : ¬ c → Fine ok may P q) :
    Fine ok may P (@_root_.ite _ c i p q) := by
  split; exacts [h ‹_›, h' ‹_›]
theorem weaken {ok₂ : Q → Prop} {p : Prog Q R α} (h : Fine ok may P p) (i : ∀ x, ok x → ok₂ x) : Fine ok₂ may P p := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih => exact ⟨i x h.1, fun r m => ih r (h.2 r m)⟩
end Fine
theorem map_congr {p : Prog Q R α} {f g : α → β} (h : Leaves (fun a => f a = g a) p) : f <$> p = g <$> p := by
  induction p with
  | ret a => exact congrArg Prog.ret h
  | draw _ _ ih => exact congrArg (Prog.draw _) (funext fun b => ih b (h b))
  | ask _ _ ih => exact congrArg (Prog.ask _) (funext fun b => ih b (h b))
end MoulinUnaided.Active.Keyed
