import Common.Tools.Law
/-! # Two programs with the same draws and calls -/
noncomputable section
namespace ExactSeeds.Proof
open Common
variable {Q Q' α β γ α' β' σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- The programs make the same draws and calls, and their results on each path meet `r`. -/
inductive Alike (r : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : r a b → Alike r (.ret a) (.ret b)
  | draw {γ : Type} (p : PMF γ) {k k'} : (∀ c, Alike r (k c) (k' c)) → Alike r (.draw p k) (.draw p k')
  | ask (x : Q) {k k'} : (∀ v, Alike r (k v) (k' v)) → Alike r (.ask x k) (.ask x k')
namespace Alike
variable {r : α → β → Prop} {r' : α' → β' → Prop} {p : Prog Q R α} {q : Prog Q R β}
theorem after {P : γ → Prop} {u : Prog Q R γ} (hu : Leaves P u) {f : γ → Prog Q R α} {g : γ → Prog Q R β}
    (h : ∀ c, P c → Alike r (f c) (g c)) : Alike r (u.bind f) (u.bind g) := by
  induction u with
  | ret a => exact h a hu
  | draw l k ih => exact .draw l fun c => ih c (hu c)
  | ask x k ih => exact .ask x fun v => ih v (hu v)
theorem same (u : Prog Q R γ) {f : γ → Prog Q R α} {g : γ → Prog Q R β} (h : ∀ c, Alike r (f c) (g c)) :
    Alike r (u.bind f) (u.bind g) := by
  induction u with
  | ret a => exact h a
  | draw l k ih => exact .draw l ih
  | ask x k ih => exact .ask x ih
theorem map (h : Alike r p q) {f : α → α'} {g : β → β'} (e : ∀ a b, r a b → r' (f a) (g b)) : Alike r' (f <$> p) (g <$> q) := by
  induction h with
  | ret c => exact .ret (e _ _ c)
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact .ask x ih
theorem serve (h : Alike r p q) (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Alike (fun x y => r x.1 y.1) (p.serve host s) (q.serve host s) := by
  induction h generalizing s with
  | ret c => exact .ret c
  | draw l _ ih => exact .draw l fun c => ih c s
  | ask x _ ih => exact same _ fun v => ih v.1 v.2
theorem via (h : Alike r p q) (host : (x : Q) → Prog Q' R' (R x)) : Alike r (p.via host) (q.via host) := by
  induction h with
  | ret c => exact .ret c
  | draw l _ ih => exact .draw l ih
  | ask x _ ih => exact same _ ih
theorem first (h : Alike r p q) (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Alike r (Prod.fst <$> p.serve host s) (Prod.fst <$> q.serve host s) := (h.serve host s).map fun _ _ => id
theorem aside {ν : (z : Q') → PMF (R' z)} {p : Prog (Q ⊕ Q') (Two R R') α} {q : Prog (Q ⊕ Q') (Two R R') β} (h : Alike r p q) :
    Alike r (Common.aside ν p) (Common.aside ν q) := h.first _ _
/-- If the first result gives the second on each path, it is true no more often. -/
theorem pr_le {p q : Prog Q R Prop} (h : Alike (· → ·) p q) (E : Env Q R) : E.Pr p ≤ E.Pr q := by
  have key (s : E.σ) : mean (lawWith E.answer p s) (fun y => ind y.1) ≤ mean (lawWith E.answer q s) fun y => ind y.1 := by
    induction h generalizing s with
    | ret c => simpa only [lawWith, mean_pure] using ind_mono c
    | draw l _ ih => simpa only [lawWith, mean_bind] using mean_mono _ fun c _ => ih c s
    | ask x _ ih => simpa only [lawWith, mean_bind] using mean_mono _ fun v _ => ih v.1 v.2
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _))
    (mean_mono _ fun s _ => key s)
end Alike
end ExactSeeds.Proof
