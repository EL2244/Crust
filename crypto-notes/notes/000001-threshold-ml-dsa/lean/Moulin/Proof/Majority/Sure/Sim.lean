import Moulin.Proof.Majority.Link.FirmScribeBase
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Shared.Games Common MoulinUnaided.Box
open Moulin.Proof.Real.Firm.Scribe (Sure Only)
open Common.Hop (play)
open scoped ENNReal
variable {I Q Z α β γ δ σ τ : Type} {R : Q → Type} {V : Z → Type}

def Sim (S : α → β → Prop) (p : Prog Z V α) (q : Prog Z V β) : Prop := ∀ g (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞),
  (∀ a b, S a b → F a ≤ F' b) → avg (fixed g p) F ≤ avg (fixed g q) F'
abbrev Both (S : σ → τ → Prop) (a : α × σ) (b : α × τ) : Prop := a.1 = b.1 ∧ S a.2 b.2
namespace Sim
variable {S : α → β → Prop} {S' : γ → δ → Prop} {p : Prog Z V α} {q : Prog Z V β}
theorem pure {a b} (h : S a b) : Sim S (Pure.pure a : Prog Z V α) (Pure.pure b) := fun g F F' e => by
  simpa only [fixed_pure, mean_pure] using e a b h
theorem bind {f : α → Prog Z V γ} {f' : β → Prog Z V δ} (h : Sim S p q) (hf : ∀ a b, S a b → Sim S' (f a) (f' b)) :
    Sim S' (p >>= f) (q >>= f') := fun g F F' e => by
  simp only [fixed_bind, mean_bind]
  exact h g _ _ fun a b s => hf a b s g F F' e
theorem mono {S₂ : α → β → Prop} (h : Sim S p q) (m : ∀ a b, S a b → S₂ a b) : Sim S₂ p q :=
  fun g F F' e => h g F F' fun a b s => e a b (m a b s)
theorem map {f : α → γ} {f' : β → δ} (h : Sim (fun a b => S' (f a) (f' b)) p q) : Sim S' (f <$> p) (f' <$> q) := fun g F F' e => by
  simp only [fixed_map, mean_map]
  exact h g _ _ fun a b s => e _ _ s
theorem right {f : β → δ} {S' : α → δ → Prop} (h : Sim (fun a b => S' a (f b)) p q) : Sim S' p (f <$> q) :=
  id_map p ▸ map (f := id) h
theorem refl {S : α → α → Prop} (h : Sure (fun a => S a a) p) : Sim S p p := fun g F F' e =>
  mean_mono _ fun a m => e a a (h.fixed g a m)
theorem same {f : α → γ} {f' : α → δ} (h : Sure (fun a => S' (f a) (f' a)) p) : Sim S' (f <$> p) (f' <$> p) :=
  map ((refl (S := fun a b => a = b ∧ S' (f a) (f' a)) (h.mono fun _ e => ⟨rfl, e⟩)).mono fun _ _ e => e.1 ▸ e.2)
theorem skip {r : Prog Z V γ} {f : γ → Prog Z V β} {P : γ → Prop} (hr : Sure P r) (h : ∀ c, P c → Sim S p (f c)) :
    Sim S p (r >>= f) := fun g F F' e => by
  simp only [fixed_bind, mean_bind]
  exact (mean_const (fixed g r) _).ge.trans (mean_mono _ fun c m => h c (hr.fixed g c m) g F F' e)
theorem sure {P : β → Prop} (h : Sim S p q) (hq : Sure P q) : Sim (fun a b => S a b ∧ P b) p q := fun g F F' e =>
  (h g F (fun b => if P b then F' b else ⊤) fun a b s => by split_ifs with k; exacts [e a b ⟨s, k⟩, le_top]).trans
    (mean_mono _ fun b m => by rw [if_pos (hq.fixed g b m)])
theorem serve {c : Q → Prop} {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {S : σ → τ → Prop}
    (hh : ∀ x s t, c x → S s t → Sim (Both S) (h x s) (h' x t)) {A : Prog Q R α} (hA : Only c A) :
    ∀ s t, S s t → Sim (Both S) (A.serve h s) (A.serve h' t) := by
  induction A with
  | ret a => exact fun _ _ e => pure ⟨rfl, e⟩
  | draw μ k ih =>
    exact fun s t e => bind (p := sample μ) (q := sample μ) (f := fun b => (k b).serve h s) (f' := fun b => (k b).serve h' t)
      (refl (S := Eq) (.all fun _ => rfl)) fun b _ r => r ▸ ih b (hA b) s t e
  | ask x k ih => exact fun s t e => (hh x s t hA.1 e).bind fun a b r => by rw [← r.1]; exact ih _ (hA.2 _) _ _ r.2
theorem play_le {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {S : σ → τ → Prop}
    {f : Prog Z V (I × σ)} {f' : Prog Z V (I × τ)} (hf : Sim (Both S) f f') (hh : ∀ x s t, S s t → Sim (Both S) (h x s) (h' x t))
    {l : α → σ → Prog Z V Bool} {l' : α → τ → Prog Z V Bool} (g)
    (hl : ∀ a s t, S s t → fixed g (l a s) true ≤ fixed g (l' a t) true) (A : I → Prog Q R α) :
    fixed g (play f h l A) true ≤ fixed g (play f' h' l' A) true := by
  have all (p : Prog Q R α) : Only (fun _ => True) p := by
    induction p with
    | ret b => trivial
    | draw μ k ih => exact ih
    | ask x k ih => exact ⟨trivial, ih⟩
  simp only [play, fixed_bind, Hop.bind_true]
  refine hf g _ _ fun a b e => ?_
  rw [← e.1]
  exact serve (fun x s t _ => hh x s t) (all _) _ _ e.2 g _ _ fun r r' e => by rw [← e.1]; exact hl _ _ _ e.2
end Sim
end MoulinUnaided.Whole.StrongWin
