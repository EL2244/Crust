import Frm.SigGhost
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical

theorem le_late {H B A C M : Type} {R R' : Res H B A C} (κ : M → Dist R.σ) (Rel : M → R'.σ → Prop) (Good : (R.σ → Rat) → Prop)
    (good : ∀ (α : Type) (T : Prog (H ⊕ A) (B ⊕ C) α) (g : α → Rat), Good fun s => (T.run R.sys.step s).E fun r => g r.1)
    (init : ∀ (f : R.σ → Rat) (f' : R'.σ → Rat), (∀ m s, Rel m s → (κ m).E f ≤ f' s) → R.init.E f ≤ R'.init.E f')
    (step : ∀ m s q, Rel m s → ∀ (f : (B ⊕ C) × R.σ → Rat) (f' : (B ⊕ C) × R'.σ → Rat), (∀ a, Good fun t => f (a, t)) →
      (∀ a m t, Rel m t → (κ m).E (fun u => f (a, u)) ≤ f' (a, t)) →
      (κ m).E (fun u => (R.sys.step u q).E f) ≤ (R'.sys.step s q).E f') : Le 0 R R' := fun α T g hg => by
  have key : ∀ (T : Prog (H ⊕ A) (B ⊕ C) α) m s, Rel m s →
      (κ m).E (fun u => (T.run R.sys.step u).E fun r => g r.1) ≤ (T.run R'.sys.step s).E fun r => g r.1 := by
    intro T
    induction T with
    | ret x =>
      intro m s _
      simp only [run, E_pure]
      exact (κ m).E_le_const (f := fun _ => g x) (hg x).1 fun _ _ => Rat.le_refl
    | ask q k ih =>
      intro m s h
      simp only [run, E_bind]
      exact step m s q h _ _ (fun a => good α (k a) g) fun a m t h => ih a m t h
    | coin d k ih =>
      intro m s h
      simp only [run, E_bind]
      rw [E_comm]
      exact E_mono _ fun b => ih b m s h
  rw [E_out, E_out, Rat.add_zero]
  exact init _ _ (key T)

theorem lazy_keep {HX HY : Type} {uY : List HY} {τ : Table HX HY} {x : HX} {r} (h : (lazy uY τ x).Supp r) :
    look r.2 x = some r.1 ∧ ∀ z y, look τ z = some y → look r.2 z = some y := by
  unfold lazy at h
  split at h
  · next y e => rw [supp_pure h]; exact ⟨e, fun _ _ a => a⟩
  · next e =>
    obtain ⟨y, -, rfl⟩ := supp_map h
    refine ⟨by simp [look], fun z y' a => ?_⟩
    by_cases c : z = x
    · subst c; rw [e] at a; cases a
    · simp only [look]; rw [if_neg (by first | exact c | exact fun e => c e.symm)]; exact a

end Frm.Con
