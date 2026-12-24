import Frm.StdGen
namespace Frm.Pre
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {HX HY α β : Type} {uY : List HY}

noncomputable def ev (τ : Table HX HY) : HP HX HY α → Option α
  | .ret a => some a
  | .ask x k => (look τ x).bind fun y => ev τ (k y)
theorem ev_ext {τ τ' : Table HX HY} (e : TExt τ τ') {p : HP HX HY α} {a : α} (h : ev τ p = some a) : ev τ' p = some a := by
  induction p with
  | ret b => exact h
  | ask x k ih =>
    simp only [ev] at h ⊢
    cases c : look τ x with
    | none => rw [c] at h; cases h
    | some y => rw [c] at h; rw [e x y c]; exact ih y h
theorem run_ev {τ : Table HX HY} {p : HP HX HY α} {a : α} (h : ev τ p = some a) (G : α × Table HX HY → Rat) :
    (p.prog.run (lazy uY) τ).E G = G (a, τ) := by
  induction p with
  | ret b => cases h; exact E_ret _ _ _ _
  | ask x k ih =>
    simp only [ev] at h
    cases c : look τ x with
    | none => rw [c] at h; cases h
    | some y => rw [c] at h; exact (E_ask _ _ _ _ _).trans ((E_lazy_some c _).trans (ih y h))
theorem ev_supp (p : HP HX HY α) {τ : Table HX HY} {r} (h : (p.prog.run (lazy uY) τ).Supp r) : ev r.2 p = some r.1 := by
  induction p generalizing τ with
  | ret a => rw [supp_pure h]; rfl
  | ask x k ih =>
    obtain ⟨z, h1, h2⟩ := supp_bind h
    simp only [ev]; rw [Std.run_ext _ h2 _ _ (Run.lazy_ext h1).1]; exact ih _ h2
theorem ev_bind (τ : Table HX HY) (p : HP HX HY α) (f : α → HP HX HY β) : ev τ (hbind p f) = (ev τ p).bind fun a => ev τ (f a) := by
  induction p with
  | ret a => rfl
  | ask x k ih => simp only [hbind, ev]; cases look τ x with | none => rfl | some y => exact ih y
theorem ev_all {q : α → Prop} {p : HP HX HY α} (h : All q p) {τ : Table HX HY} {a} (e : ev τ p = some a) : q a := by
  induction p with
  | ret b => cases e; exact h
  | ask x k ih =>
    simp only [ev] at e
    cases c : look τ x with
    | none => rw [c] at e; cases e
    | some y => rw [c] at e; exact ih y (h y) e

theorem le_ghost {H B A C M : Type} {R R' : Res H B A C} (κ : M → Dist R.σ) (Rel : M → R'.σ → Rat → Prop) (δ : Rat)
    (Good : (R.σ → Rat) → Prop) (nn : ∀ m s c, Rel m s c → 0 ≤ c)
    (good : ∀ (α : Type) (T : Prog (H ⊕ A) (B ⊕ C) α) (g : α → Rat), Good fun s => (T.run R.sys.step s).E fun r => g r.1)
    (init : ∀ (f : R.σ → Rat) (f' : R'.σ → Rat), (∀ s, 0 ≤ f' s) → (∀ m s c, Rel m s c → (κ m).E f ≤ f' s + c) →
      R.init.E f ≤ R'.init.E f' + δ)
    (step : ∀ m s c q, Rel m s c → ∀ (f : (B ⊕ C) × R.σ → Rat) (f' : (B ⊕ C) × R'.σ → Rat), (∀ a, Good fun t => f (a, t)) →
      Test f' → (∀ a m t c, Rel m t c → (κ m).E (fun u => f (a, u)) ≤ f' (a, t) + c) →
      (κ m).E (fun u => (R.sys.step u q).E f) ≤ (R'.sys.step s q).E f' + c) : Le δ R R' := fun α T g hg => by
  have key : ∀ (T : Prog (H ⊕ A) (B ⊕ C) α) m s c, Rel m s c →
      (κ m).E (fun u => (T.run R.sys.step u).E fun r => g r.1) ≤ (T.run R'.sys.step s).E (fun r => g r.1) + c := by
    intro T
    induction T with
    | ret x =>
      intro m s c h
      simp only [Prog.run, E_pure]
      exact Std.ar1 ((κ m).E_le_const (f := fun _ => g x) (hg x).1 fun _ _ => Rat.le_refl) (nn m s c h)
    | ask q k ih =>
      intro m s c h
      simp only [Prog.run, E_bind]
      exact step m s c q h _ _ (fun a => good α (k a) g)
        (fun r => ⟨E_nonneg _ fun z => (hg _).1, E_le_const _ (by decide) fun z _ => (hg _).2⟩) fun a m t c h => ih a m t c h
    | coin d k ih =>
      intro m s c h
      simp only [Prog.run, E_bind]
      rw [E_comm]
      refine Rat.le_trans (E_mono _ fun b => ih b m s c h) ?_
      rw [E_add]
      exact Std.ar2 (d.E_le_const (f := fun _ => c) (nn m s c h) fun _ _ => Rat.le_refl)
  rw [E_out, E_out]
  exact init _ _ (fun s => E_nonneg _ fun z => (hg _).1) (key T)

end Frm.Pre
