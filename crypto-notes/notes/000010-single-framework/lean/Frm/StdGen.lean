import Frm.RunInv
import Frm.StdDef
namespace Frm.Std
open Skel Skel.Prog Skel.Dist Comp Classical
variable {HX HY α β : Type} {uY : List HY}

noncomputable def ev (τ : Table HX HY) : HP HX HY α → Option α
  | .ret a => some a
  | .ask x k => (look τ x).bind fun y => ev τ (k y)
theorem run_ext (P : Prog HX HY α) {τ : Table HX HY} {r} (h : (P.run (lazy uY) τ).Supp r) : TExt τ r.2 := by
  induction P generalizing τ with
  | ret a => rw [supp_pure h]; exact TExt.refl _
  | ask x k ih => obtain ⟨z, h1, h2⟩ := supp_bind h; exact (Run.lazy_ext h1).2.trans (ih _ h2)
  | coin d k ih => obtain ⟨z, _, h2⟩ := supp_bind h; exact ih _ h2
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
    simp only [ev]; rw [run_ext _ h2 _ _ (Run.lazy_ext h1).1]; exact ih _ h2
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
theorem prog_hbind (p : HP HX HY α) (f : α → HP HX HY β) : (hbind p f).prog = p.prog.bind fun a => (f a).prog := by
  induction p with
  | ret a => rfl
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)

def Stable (uY : List HY) (f : Table HX HY → Rat) : Prop := ∀ τ x, f τ = (lazy uY τ x).E fun r => f r.2
theorem ghost {f : Table HX HY → Rat} (hf : Stable uY f) (p : HP HX HY α) (τ) :
    (p.prog.run (lazy uY) τ).E (fun r => f r.2) = f τ := by
  induction p generalizing τ with
  | ret a => exact E_ret _ _ _ _
  | ask x k ih => exact (E_ask _ _ _ _ _).trans ((E_congr _ fun (r : HY × Table HX HY) => ih r.1 r.2).trans (hf τ x).symm)

section over
variable {H B A C H' B' N D : Type} (S : Res H B A C) (π : Proto H' B' N D (H ⊕ HX) (B ⊕ HY))
def low (s : S.σ) : H ⊕ HX → Prog HX HY ((B ⊕ HY) × S.σ)
  | .inl h => .coin (S.hon s h) fun r => .ret (.inl r.1, r.2)
  | .inr x => .ask x fun y => .ret (.inr y, s)
theorem run_low (P : Prog (H ⊕ HX) (B ⊕ HY) α) (s : S.σ) (τ : Table HX HY) (G) :
    (P.run (S.par (oracle uY)).hon (s, τ)).E G = ((P.via (low S) s).run (lazy uY) τ).E fun r => G (r.1.1, (r.1.2, r.2)) := by
  refine Eq.trans ?_ (E_run_via (low S) (lazy uY) P s τ G).symm
  refine run_congr (σ := S.σ × Table HX HY) (fun z q G => ?_) P _ G
  obtain ⟨s, τ⟩ := z
  cases q with
  | inl h => exact (E_map _ _ _).trans (by simp only [wrap, low, Prog.run, E_map, E_bind, E_pure]; rfl)
  | inr x => exact (E_map _ _ _).trans (by simp [wrap, low, Prog.run, oracle])
def top (s : π.τ × S.σ) : H' ⊕ (N ⊕ (A ⊕ HX)) → Prog HX HY ((B' ⊕ (D ⊕ (C ⊕ HY))) × (π.τ × S.σ))
  | .inl h => ((π.hon s.1 h).via (low S) s.2).map fun r => (.inl r.1.1, (r.1.2, r.2))
  | .inr (.inl n) => ((π.net s.1 n).via (low S) s.2).map fun r => (.inr (.inl r.1.1), (r.1.2, r.2))
  | .inr (.inr (.inl a)) => .coin (S.adv s.2 a) fun r => .ret (.inr (.inr (.inl r.1)), (s.1, r.2))
  | .inr (.inr (.inr x)) => .ask x fun y => .ret (.inr (.inr (.inr y)), s)
theorem stable_on (hY : uY ≠ []) (T : Prog (H' ⊕ (N ⊕ (A ⊕ HX))) (B' ⊕ (D ⊕ (C ⊕ HY))) α) (g : α → Rat) (t : π.τ) (s : S.σ) :
    Stable uY fun τ => (T.run (π.on (S.par (oracle uY))).sys.step (t, (s, τ))).E fun r => g r.1 := by
  have e : ∀ τ, (T.run (π.on (S.par (oracle uY))).sys.step (t, (s, τ))).E (fun r => g r.1) =
      ((T.via (top S π) (t, s)).run (lazy uY) τ).E fun r => g r.1.1 := fun τ => by
    have a := Prog.run_map (st := wrap (top S π) (lazy uY)) (st' := (π.on (S.par (oracle uY))).sys.step)
      (fun z : (π.τ × S.σ) × Table HX HY => (z.1.1, (z.1.2, z.2))) (fun z q G => by
        obtain ⟨⟨t, s⟩, τ⟩ := z
        rcases q with h | n | a | x
        · simp only [E_map, wrap, top, E_run_map]; exact run_low S _ s τ _
        · simp only [E_map, wrap, top, E_run_map]; exact run_low S _ s τ _
        · simp [wrap, top, Prog.run]
        · refine Eq.trans (b := (lazy uY τ x).E fun r => G (.inr (.inr (.inr r.1)), (t, (s, r.2)))) ?_ ?_
          · simp only [E_map]; rfl
          · simp only [wrap, top, Prog.run, E_map, E_bind, E_pure]) T ((t, s), τ) fun r => g r.1
    exact a.trans (E_run_via (top S π) (lazy uY) T (t, s) τ fun r => g r.1).symm
  intro τ x
  exact (e τ).trans ((run_lazy_presample hY (T.via (top S π) (t, s)) τ x fun r => g r.1).trans
    (E_congr _ fun (r : HY × Table HX HY) => (e r.2).symm))
end over

theorem ar1 {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a ≤ b + c := by grind
theorem ar2 {a b c : Rat} (h : b ≤ c) : a + b ≤ a + c := by grind
theorem le_ghost {H B A C M : Type} {R R' : Res H B A C} (κ : M → Dist R.σ) (Rel : M → R'.σ → Rat → Prop) (δ : Rat)
    (Good : (R.σ → Rat) → Prop) (nn : ∀ m s c, Rel m s c → 0 ≤ c)
    (good : ∀ (α : Type) (T : Prog (H ⊕ A) (B ⊕ C) α) (g : α → Rat), Good fun s => (T.run R.sys.step s).E fun r => g r.1)
    (init : ∀ (f : R.σ → Rat) (f' : R'.σ → Rat), (∀ s, 0 ≤ f' s) → (∀ m s c, Rel m s c → (κ m).E f ≤ f' s + c) →
      R.init.E f ≤ R'.init.E f' + δ)
    (step : ∀ m s c q, Rel m s c → ∀ (f : (B ⊕ C) × R.σ → Rat) (f' : (B ⊕ C) × R'.σ → Rat), (Good fun u => (R.sys.step u q).E f) →
      Test f' → (∀ a m t c, Rel m t c → (κ m).E (fun u => f (a, u)) ≤ f' (a, t) + c) →
      (κ m).E (fun u => (R.sys.step u q).E f) ≤ (R'.sys.step s q).E f' + c) : Le δ R R' := fun α T g hg => by
  have key : ∀ (T : Prog (H ⊕ A) (B ⊕ C) α) m s c, Rel m s c →
      (κ m).E (fun u => (T.run R.sys.step u).E fun r => g r.1) ≤ (T.run R'.sys.step s).E (fun r => g r.1) + c := by
    intro T
    induction T with
    | ret x =>
      intro m s c h
      simp only [Prog.run, E_pure]
      exact ar1 ((κ m).E_le_const (f := fun _ => g x) (hg x).1 fun _ _ => Rat.le_refl) (nn m s c h)
    | ask q k ih =>
      intro m s c h
      simp only [Prog.run, E_bind]
      exact step m s c q h _ _ (by have := good α (.ask q k) g; simp only [Prog.run, E_bind] at this; exact this)
        (fun r => ⟨E_nonneg _ fun z => (hg _).1, E_le_const _ (by decide) fun z _ => (hg _).2⟩) fun a m t c h => ih a m t c h
    | coin d k ih =>
      intro m s c h
      simp only [Prog.run, E_bind]
      rw [E_comm]
      refine Rat.le_trans (E_mono _ fun b => ih b m s c h) ?_
      rw [E_add]
      exact ar2 (d.E_le_const (f := fun _ => c) (nn m s c h) fun _ _ => Rat.le_refl)
  rw [E_out, E_out]
  exact init _ _ (fun s => E_nonneg _ fun z => (hg _).1) (key T)

end Frm.Std
