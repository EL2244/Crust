import Graupel.Adaptive.Keygen.Proof.Made.Plan
/-! # Two programs that make the same calls and draws -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made
open Classical Function Common
variable {Q Q' α α' β β' σ σ' : Type} {R : Q → Type} {R' : Q' → Type}

theorem _root_.Graupel.Adaptive.Keygen.Keyed.Keeps.leaves {G : Q → Prop} {P : α → Prop} {p : Prog Q R α} (h : Keyed.Keeps G P p) : Leaves P p := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h.2 r)
/-- The two programs make the same draws and calls, and their results meet Rel. -/
inductive Sim (Rel : α → α' → Prop) : Prog Q R α → Prog Q R α' → Prop
  | ret {a a'} : Rel a a' → Sim Rel (.ret a) (.ret a')
  | draw {γ : Type} {p : PMF γ} {k k'} : (∀ b, Sim Rel (k b) (k' b)) → Sim Rel (.draw p k) (.draw p k')
  | ask {x k k'} : (∀ r, Sim Rel (k r) (k' r)) → Sim Rel (.ask x k) (.ask x k')
namespace Sim
variable {Rel : α → α' → Prop} {Rel' : β → β' → Prop} {p : Prog Q R α} {p' : Prog Q R α'}
theorem pure {a a'} (h : Rel a a') : Sim Rel (Pure.pure a : Prog Q R α) (Pure.pure a') := .ret h
theorem bind {f : α → Prog Q R β} {f' : α' → Prog Q R β'} (h : Sim Rel p p') (hf : ∀ a a', Rel a a' → Sim Rel' (f a) (f' a')) :
    Sim Rel' (p >>= f) (p' >>= f') := by
  show Sim Rel' (p.bind f) (p'.bind f')
  induction h with
  | ret r => exact hf _ _ r
  | draw _ ih => exact .draw ih
  | ask _ ih => exact .ask ih
theorem map {f : α → β} {f' : α' → β'} (h : Sim Rel p p') (hf : ∀ a a', Rel a a' → Rel' (f a) (f' a')) : Sim Rel' (f <$> p) (f' <$> p') :=
  h.bind fun a a' r => .ret (hf a a' r)
theorem refl (p : Prog Q R α) : Sim Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw l k ih => exact .draw ih
  | ask x k ih => exact .ask ih
/-- One program under two maps. -/
theorem same (p : Prog Q R α) {f : α → β} {f' : α → β'} (hf : ∀ a, Rel' (f a) (f' a)) : Sim Rel' (f <$> p) (f' <$> p) :=
  (refl p).map fun a _ e => e ▸ hf a
theorem mono {Rel₂ : α → α' → Prop} (h : Sim Rel p p') (e : ∀ a a', Rel a a' → Rel₂ a a') : Sim Rel₂ p p' := by
  simpa using h.map (f := id) (f' := id) e
theorem ite {c : Prop} {d d' : Decidable c} {q q'} (h : c → Sim Rel p p') (h' : ¬ c → Sim Rel q q') :
    Sim Rel (@_root_.ite _ c d p q) (@_root_.ite _ c d' p' q') := by
  by_cases e : c
  · rw [if_pos e, if_pos e]; exact h e
  · rw [if_neg e, if_neg e]; exact h' e
theorem leaves {P : α → Prop} (h : Sim Rel p p') (l : Leaves P p) : Sim (fun a a' => Rel a a' ∧ P a) p p' := by
  induction h with
  | ret r => exact .ret ⟨r, l⟩
  | draw _ ih => exact .draw fun b => ih b (l b)
  | ask _ ih => exact .ask fun r => ih r (l r)
/-- One program over two hosts, on calls that meet G. -/
theorem serve {G : Q → Prop} {P : α → Prop} {I : σ → σ' → Prop} {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {g' : (x : Q) → σ' → Prog Q' R' (R x × σ')}
    (e : ∀ x s s', G x → I s s' → Sim (fun r r' => r.1 = r'.1 ∧ I r.2 r'.2) (g x s) (g' x s')) {p : Prog Q R α} (h : Keyed.Keeps G P p)
    {s s'} (i : I s s') : Sim (fun r r' => (r.1 = r'.1 ∧ P r.1) ∧ I r.2 r'.2) (p.serve g s) (p.serve g' s') := by
  induction p generalizing s s' with
  | ret a => exact .ret ⟨⟨rfl, h⟩, i⟩
  | draw l k ih => exact .draw fun b => ih b (h b) i
  | ask x k ih => exact (e x s s' h.1 i).bind fun r r' m => by rw [← m.1]; exact ih r.1 (h.2 r.1) m.2
theorem coupled (h : Sim Rel p p') (g : (x : Q) → σ → PMF (R x × σ)) (s : σ) :
    Coupled (fun r r' => Rel r.1 r'.1 ∧ r.2 = r'.2) 1 0 (lawWith g p s) (lawWith g p' s) := by
  induction h generalizing s with
  | ret r => exact .pure ⟨r, rfl⟩
  | draw _ ih => exact ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) fun b _ e => by subst e; exact ih b s).mono (fun _ _ => id) (by simp) (by simp)
  | ask _ ih => exact ((Coupled.refl _).bind (k₂ := 1) (ε₂ := 0) fun r _ e => by subst e; exact ih r.1 r.2).mono (fun _ _ => id) (by simp) (by simp)
end Sim

/-- Two programs over two hosts, from states that I relates. -/
def Both (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (g' : (x : Q) → σ → Prog Q' R' (R x × σ)) (I : σ → σ → Prop) (Rel : α → α' → Prop)
    (p : Prog Q R α) (p' : Prog Q R α') : Prop :=
  ∀ s s', I s s' → Sim (fun r r' => Rel r.1 r'.1 ∧ I r.2 r'.2) (p.serve g s) (p'.serve g' s')
namespace Both
variable {g g' : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → σ → Prop} {Rel : α → α' → Prop} {Rel' : β → β' → Prop}
  {p : Prog Q R α} {p' : Prog Q R α'}
theorem pure {a a'} (h : Rel a a') : Both g g' I Rel (Pure.pure a) (Pure.pure a') := fun _ _ i => .ret ⟨h, i⟩
theorem bind {f : α → Prog Q R β} {f' : α' → Prog Q R β'} (h : Both g g' I Rel p p') (hf : ∀ a a', Rel a a' → Both g g' I Rel' (f a) (f' a')) :
    Both g g' I Rel' (p >>= f) (p' >>= f') := fun s s' i => by
  rw [serve_seq, serve_seq]; exact (h s s' i).bind fun r r' m => hf _ _ m.1 _ _ m.2
theorem map {f : α → β} {f' : α' → β'} (h : Both g g' I Rel p p') (hf : ∀ a a', Rel a a' → Rel' (f a) (f' a')) :
    Both g g' I Rel' (f <$> p) (f' <$> p') := h.bind fun a a' r => pure (hf a a' r)
theorem ite {c : Prop} {d d' : Decidable c} {q q'} (h : c → Both g g' I Rel p p') (h' : ¬ c → Both g g' I Rel q q') :
    Both g g' I Rel (@_root_.ite _ c d p q) (@_root_.ite _ c d' p' q') := by
  by_cases e : c
  · rw [if_pos e, if_pos e]; exact h e
  · rw [if_neg e, if_neg e]; exact h' e
theorem elim {γ : Type} (o : Option γ) {f : γ → Prog Q R α} {f' : γ → Prog Q R α'} (h : Both g g' I Rel p p') (h' : ∀ a, Both g g' I Rel (f a) (f' a)) :
    Both g g' I Rel (o.elim p f) (o.elim p' f') := by cases o; exacts [h, h' _]
theorem sample (μ : PMF α) : Both g g' I Eq (sample μ) (sample μ) := fun _ _ i => .draw fun _ => .ret ⟨rfl, i⟩
theorem call {x x' : Q} {Rel : R x → R x' → Prop} (h : ∀ s s', I s s' → Sim (fun r r' => Rel r.1 r'.1 ∧ I r.2 r'.2) (g x s) (g' x' s')) :
    Both g g' I Rel (call x) (call x') := fun s s' i => by rw [serve_call, serve_call]; exact h s s' i
theorem each : ∀ {n : ℕ} {f f' : Fin n → Prog Q R α}, (∀ j, Both g g' I Eq (f j) (f' j)) → Both g g' I Eq (each n f) (each n f')
  | 0, _, _, _ => pure rfl
  | _ + 1, _, _, h => (h 0).bind fun _ _ e => (each fun j => h j.succ).bind fun _ _ e' => pure (by rw [e, e'])
end Both
end Graupel.Adaptive.Keygen.Made
