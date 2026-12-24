import Common.Tools.Coupled
import Common.Tools.Law
import Common.Tools.Mean
/-! # Tools for Seeds: runs coupled step by step, runs that may die, and uniform tables read at injective places -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open scoped ENNReal
variable {Q α σ τ : Type} {R : Q → Type}

theorem runs_rel {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop}
    (hh : ∀ x s t, Inv s t → Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t)) (p : Prog Q R α) {s t} (hs : Inv s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, hs⟩
  | draw l k ih =>
    have := (Coupled.refl l).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2)
      (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b hs
    simpa [lawWith] using this
  | ask x k ih =>
    have := (hh x s t hs).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2)
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        obtain ⟨e1, e2⟩ := e; have := ih r.1 e2; rwa [e1] at this ⊢
    simpa [lawWith] using this
/-- Coupled runs in which the right side may die; then all is allowed. -/
theorem runs_dead {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ → PMF (R x × σ)} {Dead : σ → Prop}
    (stays : ∀ x t, Dead t → ∀ r ∈ (h' x t).support, Dead r.2)
    (hh : ∀ x s, ¬ Dead s → Coupled (fun r r' => r = r' ∨ Dead r'.2) 1 0 (h x s) (h' x s)) (p : Prog Q R α) {s t} (hs : s = t ∨ Dead t) :
    Coupled (fun r r' => r = r' ∨ Dead r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (hs.imp (by rintro rfl; rfl) id)
  | draw l k ih =>
    have := (Coupled.refl l).bind (Rel₂ := fun r r' => r = r' ∨ Dead r'.2)
      (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b hs
    simpa [lawWith] using this
  | ask x k ih =>
    rcases hs with rfl | d
    · by_cases d : Dead s
      · exact Coupled.of_forall _ fun b hb _ => .inr (lawWith_inv (Inv := Dead) (fun x t d r hr => stays x t d r hr) _ d b hb)
      have := (hh x s d).bind (Rel₂ := fun r r' => r = r' ∨ Dead r'.2)
        (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
          rcases e with rfl | e
          · exact ih r.1 (.inl rfl)
          · exact Coupled.of_forall _ fun b hb _ => .inr (lawWith_inv (Inv := Dead) (fun x t d r hr => stays x t d r hr) _ e b hb)
      simpa [lawWith] using this
    · exact Coupled.of_forall _ fun b hb _ => .inr (lawWith_inv (Inv := Dead) (fun x t d r hr => stays x t d r hr) _ d b hb)
theorem mean_le_of_coupled {β β' : Type} {P : PMF β} {P' : PMF β'} {Rel : β → β' → Prop} (c : Coupled Rel 1 0 P P') {F : β → ℝ≥0∞} {F' : β' → ℝ≥0∞}
    (h1 : ∀ a, F a ≤ 1) (h : ∀ a b, Rel a b → F a ≤ F' b) : mean P F ≤ mean P' F' := by
  simpa using c F F' h1 h
variable {I P V : Type} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P] [Fintype V] [Nonempty V]
/-- A uniform table read at injective places is uniform. -/
theorem mean_unif_comp {f : I → P} (hf : Injective f) (G : (I → V) → ℝ≥0∞) :
    mean (unif (P → V)) (fun a => G (a ∘ f)) = mean (unif (I → V)) G := by
  classical
  let e : (P → V) ≃ (Set.range f → V) × ({y // y ∉ Set.range f} → V) := Equiv.piEquivPiSubtypeProd (· ∈ Set.range f) fun _ => V
  let e' : (Set.range f → V) ≃ (I → V) := Equiv.arrowCongr (Equiv.ofInjective f hf).symm (Equiv.refl V)
  have key (a : P → V) : a ∘ f = e' (e a).1 := by
    funext i; simp [e, e', Equiv.piEquivPiSubtypeProd, Equiv.arrowCongr]
  simp only [key]
  rw [mean_unif_congr e (fun x => G (e' x.1)), mean_unif_prod]
  simp only [mean_const]
  exact mean_unif_congr e' G
theorem mean_unif_eval (i : P) (G : V → ℝ≥0∞) : mean (unif (P → V)) (fun k => G (k i)) = mean (unif V) G := by
  have h1 := mean_unif_comp (I := Unit) (P := P) (V := V) (f := fun _ => i) (fun _ _ _ => rfl) fun w => G (w ())
  have h2 := mean_unif_congr (Equiv.funUnique Unit V) G
  exact h1.trans h2
end Gyre.Party.Seeds
