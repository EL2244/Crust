import Nunatak.Engine.Proof.Hosts.Inv
/-! # Small tools for the hosts: results on every path, and programs that agree until a dead result

`Leaves P p` says that every result of `p`, on any answers and draws, meets `P`. The rules below follow the shape of a
program in `do` notation.

`Twin D p p'` says that two programs make the same draws and calls in the same order, and that at each end their results are
equal or both meet `D` (both *dead*). Then a run of either under any host gives each result that is not dead the same mass
(`lawWith_twin`), and so does a host built from either (`under_twin`). -/
noncomputable section
namespace Nunatak.Engine.Hosts
open Classical Function Common
open scoped ENNReal

variable {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Results on every path -/
theorem leaves_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem leaves_bind {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves (fun a => Leaves P (f a)) p) :
    Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (hP : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact hP a h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_true {P : α → Prop} (hP : ∀ a, P a) (p : Prog Q R α) : Leaves P p := by
  induction p with
  | ret a => exact hP a
  | draw d k ih => exact fun b => ih b
  | ask x k ih => exact fun r => ih r
theorem leaves_bind_of {G : α → Prop} {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves G p)
    (hf : ∀ a, G a → Leaves P (f a)) : Leaves P (p >>= f) :=
  leaves_bind (leaves_mono hp hf)
theorem leaves_bind_all {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) :=
  leaves_bind (leaves_true hf p)
theorem leaves_map {P : β → Prop} {p : Prog Q R α} (j : α → β) (h : Leaves (fun a => P (j a)) p) : Leaves P (j <$> p) :=
  leaves_bind h
theorem leaves_and {P P' : α → Prop} {p : Prog Q R α} (h₁ : Leaves P p) (h₂ : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h₁, h₂⟩
  | draw d k ih => exact fun b => ih b (h₁ b) (h₂ b)
  | ask x k ih => exact fun r => ih r (h₁ r) (h₂ r)
/-- A state that a host keeps along a served program. -/
theorem leaves_serve {B : σ → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (stay : ∀ x s, B s → Leaves (fun r => B r.2) (h x s))
    (p : Prog Q R α) (s : σ) (hs : B s) : Leaves (fun r => B r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw d f ih => exact fun b => ih b s hs
  | ask x f ih => exact leaves_bind_of (stay x s hs) fun r hr => ih r.1 r.2 hr
/-- Each result of a run of a program, under any host, meets what the program's results meet on every path. -/
theorem mem_lawWith_of_leaves {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (g : (x : Q) → τ → PMF (R x × τ)) (t : τ) :
    ∀ r ∈ (lawWith g p t).support, P r.1 := lawWith_leaves (h := g) hp t
/-- Each result of a host built from a program host, on every path, meets what the program's results meet. -/
theorem mem_under_of_leaves {P : (x : Q) → R x × σ → Prop} (g : (y : Q') → τ → PMF (R' y × τ))
    (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (u : σ × τ) (hk : Leaves (P x) (k x u.1)) :
    ∀ r ∈ (under g k x u).support, P x (r.1, r.2.1) := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact mem_lawWith_of_leaves hk g u.2 y hy

/-! ## Programs that agree until a dead result -/
/-- Two programs make the same draws and calls in the same order, and at each end their results are equal or both dead. -/
inductive Twin (D : α → Prop) : Prog Q R α → Prog Q R α → Prop
  | ret {a b : α} : (a = b ∨ (D a ∧ D b)) → Twin D (.ret a) (.ret b)
  | draw {β : Type} (d : PMF β) {k k' : β → Prog Q R α} : (∀ b, Twin D (k b) (k' b)) → Twin D (.draw d k) (.draw d k')
  | ask (x : Q) {k k' : R x → Prog Q R α} : (∀ r, Twin D (k r) (k' r)) → Twin D (.ask x k) (.ask x k')
  /-- A draw of a point mass on the right is its value. -/
  | pureR {β : Type} (w : β) {p : Prog Q R α} {k' : β → Prog Q R α} : Twin D p (k' w) → Twin D p (.draw (PMF.pure w) k')

theorem Twin.refl (D : α → Prop) (p : Prog Q R α) : Twin D p p := by
  induction p with
  | ret a => exact .ret (.inl rfl)
  | draw d k ih => exact .draw d ih
  | ask x k ih => exact .ask x ih
theorem Twin.pure {D : α → Prop} {a b : α} (h : a = b ∨ (D a ∧ D b)) : Twin D (pure a : Prog Q R α) (pure b) := .ret h
/-- A shared first part, with twin continuations on the results that it can give. -/
theorem Twin.bind {D : β → Prop} {G : α → Prop} {p : Prog Q R α} {f f' : α → Prog Q R β} (hp : Leaves G p)
    (hf : ∀ a, G a → Twin D (f a) (f' a)) : Twin D (p >>= f) (p >>= f') := by
  induction p with
  | ret a => exact hf a hp
  | draw d k ih => exact .draw d fun b => ih b (hp b)
  | ask x k ih => exact .ask x fun r => ih r (hp r)
theorem Twin.bind_all {D : β → Prop} (p : Prog Q R α) {f f' : α → Prog Q R β} (hf : ∀ a, Twin D (f a) (f' a)) :
    Twin D (p >>= f) (p >>= f') := Twin.bind (G := fun _ => True) (leaves_true (fun _ => trivial) p) fun a _ => hf a
/-- Twin programs give each result that is not dead the same mass, under any host. -/
theorem lawWith_twin {D : α → Prop} {p p' : Prog Q R α} (hp : Twin D p p') (g : (x : Q) → τ → PMF (R x × τ)) (t : τ)
    (r : α × τ) (hr : ¬ D r.1) : lawWith g p t r = lawWith g p' t r := by
  induction hp generalizing t with
  | @ret a b h =>
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · show (PMF.pure (a, t)) r = (PMF.pure (b, t)) r
      rw [PMF.pure_apply, PMF.pure_apply, if_neg, if_neg]
      · rintro rfl; exact hr hb
      · rintro rfl; exact hr ha
  | draw d k ih =>
    show (d.bind fun b => lawWith g _ t) r = (d.bind fun b => lawWith g _ t) r
    rw [PMF.bind_apply, PMF.bind_apply]
    exact tsum_congr fun b => by rw [ih b t]
  | ask x k ih =>
    show ((g x t).bind fun y => lawWith g _ y.2) r = ((g x t).bind fun y => lawWith g _ y.2) r
    rw [PMF.bind_apply, PMF.bind_apply]
    exact tsum_congr fun y => by rw [ih y.1 y.2]
  | pureR w _ ih =>
    show _ = ((PMF.pure w).bind fun b => lawWith g _ t) r
    rw [PMF.pure_bind]; exact ih t
/-- Hosts built from twin programs give each result whose state is not dead the same mass. -/
theorem under_twin {D : σ → Prop} (g : (y : Q') → τ → PMF (R' y × τ)) {k k' : (x : Q) → σ → Prog Q' R' (R x × σ)} (x : Q)
    (u : σ × τ) (h : Twin (fun r => D r.2) (k x u.1) (k' x u.1)) (r : R x × σ × τ) (hr : ¬ D r.2.1) :
    under g k x u r = under g k' x u r := by
  unfold under
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun y => ?_
  by_cases e : r = (y.1.1, y.1.2, y.2)
  · rw [if_pos e, if_pos e]
    exact lawWith_twin h g u.2 y (by subst e; exact hr)
  · rw [if_neg e, if_neg e]
end Nunatak.Engine.Hosts
