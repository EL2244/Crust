import Ogive.Proof.Pairs.MatchPlan
/-! # Rules for both runs on code with shadows -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit.Block
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {α β α' β' : Type} {A : Mat} {s : Pair} {c : Cells slots Γ}
  {t t' : Shade slots Γ} {ℓ : Trace slots Γ} {T : Written slots Γ} {κ : Named.Deep slots Γ}
section
variable {q : Named.Below slots Γ β} {P : α × Shade slots Γ → Trace slots Γ × Written slots Γ → β → Named.Deep slots Γ → Prop}
theorem left {x : Code slots Γ α'} {f : α' → Code slots Γ α} (n : Hush x) (h : Sound (asked (said A s c T) (x t) ++ ℓ) →
    Le A s c (f (eval (said A s c T) (x t)).1 (eval (said A s c T) (x t)).2) (asked (said A s c T) (x t) ++ ℓ, T) q κ P) :
    Le A s c ((x >>= f) t) (ℓ, T) q κ P := Le.left (p₁ := x t) (f := fun r => f r.1 r.2) (n t) h
theorem op {x : Op slots Γ} {f : x.Reply → Code slots Γ α} (n : Soft x) (h : Sound (x :: ℓ) → Le A s c (f (said A s c T x) t) (x :: ℓ, T) q κ P) :
    Le A s c ((Sym.op x >>= f) t) (ℓ, T) q κ P := left (Hush.op x n) h
theorem mark {e : Event slots Γ} {f : Unit → Code slots Γ α} (h : Sound (.mark e :: ℓ) → Le A s c (f () t) (.mark e :: ℓ, T) q κ P) :
    Le A s c ((Sym.mark e >>= f) t) (ℓ, T) q κ P := op (x := .mark e) trivial h
theorem check {e : Prop} {f : Unit → Code slots Γ α} (h : e → Sound (.check e :: ℓ) → Le A s c (f () t) (.check e :: ℓ, T) q κ P) :
    Le A s c ((Sym.check e >>= f) t) (ℓ, T) q κ P := op (x := .check e) trivial fun n => h n.1 n
theorem unlock {L} {f : Unit → Code slots Γ α} (h : Sound (.unlock L :: ℓ) → Le A s c (f () t) (.unlock L :: ℓ, wrote A s c T L) q κ P) :
    Le A s c ((Sym.op (.unlock L) >>= f) t) (ℓ, T) q κ P := Le.unlock (f := fun r => f r t) h
theorem run {p : Pairs.Code slots Γ α'} {f : α' → Code slots Γ α} (n : NoDraw p) (h : Sound ((asked (shown c T) p).map .pub ++ ℓ) →
    Le A s c (f (eval (shown c T) p) (grown (shown c T) t (asked (shown c T) p))) ((asked (shown c T) p).map .pub ++ ℓ, T) q κ P) :
    Le A s c ((Sym.run p >>= f) t) (ℓ, T) q κ P := by
  refine left (Hush.run n) ?_
  rw [eval_run (ans := said A s c T) t (fun _ => rfl), asked_run (ans := said A s c T) t fun _ => rfl]; exact h
end
section
variable {p : Below slots Γ α} {l} {P : α → Trace slots Γ × Written slots Γ → β × Shade slots Γ → Named.Deep slots Γ → Prop}
theorem right {y : Named.Code slots Γ β'} {j : β' → Named.Code slots Γ β} (n : Firm y) {b t₂ κ₂} (e : evR A s c (y t') κ = ((b, t₂), κ₂))
    (h : Le A s c p l (j b t₂) κ₂ P) : Le A s c p l ((y >>= j) t') κ P :=
  Le.right (q₁ := y t') (j := fun r => j r.1 r.2) (n t') (by rw [e]; exact h)
end
section
variable {l : Trace slots Γ × Written slots Γ}
theorem bind {x : Code slots Γ α'} {f : α' → Code slots Γ α} {y : Named.Code slots Γ β'} {j : β' → Named.Code slots Γ β} {P}
    (h : Le A s c (x t) l (y t') κ fun r l r' κ => Le A s c (f r.1 r.2) l (j r'.1 r'.2) κ P) : Le A s c ((x >>= f) t) l ((y >>= j) t') κ P :=
  Le.bind (p := x t) (q := y t') (f := fun r => f r.1 r.2) (j := fun r => j r.1 r.2) h
theorem map {x : Code slots Γ α'} {f : α' → α} {y : Named.Code slots Γ β'} {j : β' → β} {P}
    (h : Le A s c (x t) l (y t') κ fun r l r' κ => P (f r.1, r.2) l (j r'.1, r'.2) κ) : Le A s c ((f <$> x) t) l ((j <$> y) t') κ P :=
  Le.map (p := x t) (q := y t') (f := fun r => (f r.1, r.2)) (j := fun r => (j r.1, r.2)) h
theorem pure {a : α} {b : β} {P} (h : Sound l.1 → P (a, t) l (b, t') κ) :
    Le A s c ((Pure.pure a : Code slots Γ α) t) l ((Pure.pure b : Named.Code slots Γ β) t') κ P := Le.pure h
/-- A loop on both sides. -/
theorem each {n : ℕ} {f : Fin n → Code slots Γ α} {j : Fin n → Named.Code slots Γ β}
    (I : ℕ → Shade slots Γ → Trace slots Γ × Written slots Γ → Shade slots Γ → Named.Deep slots Γ → Prop) (R : Fin n → β → Prop)
    (step : ∀ i : Fin n, ∀ t l t' κ, I i t l t' κ → Le A s c (f i t) l (j i t') κ fun r l r' κ => R i r'.1 ∧ I (i + 1) r.2 l r'.2 κ) (h : I 0 t l t' κ) :
    Le A s c (Common.each n f t) l (Common.each n j t') κ fun r l r' κ => (∀ i, R i (r'.1 i)) ∧ I n r.2 l r'.2 κ := by
  induction n generalizing I t l t' κ with
  | zero => exact Le.pure fun _ => ⟨fun i => i.elim0, h⟩
  | succ n ih =>
    refine bind ((step 0 t l t' κ h).mono fun r l r' κ _ e => bind ?_)
    refine (ih (fun m => I (m + 1)) (fun i => R i.succ) (fun i => step i.succ) e.2).mono fun u l u' κ _ e' => pure fun _ => ⟨fun i => ?_, e'.2⟩
    cases i using Fin.cases; exacts [e.1, e'.1 _]
end
/-- A loop on the right whose values are known. -/
theorem evR_each {n : ℕ} {j : Fin n → Named.Code slots Γ β} (y : Fin n → β) (I : Shade slots Γ → Named.Deep slots Γ → Prop)
    (step : ∀ i t' κ, I t' κ → ∃ t₂ κ₂, evR A s c (j i t') κ = ((y i, t₂), κ₂) ∧ I t₂ κ₂) (h : I t' κ) :
    ∃ t₂ κ₂, evR A s c (Common.each n j t') κ = ((y, t₂), κ₂) ∧ I t₂ κ₂ := by
  induction n generalizing t' κ with
  | zero => exact ⟨t', κ, congrArg (fun y => ((y, t'), κ)) (funext fun i => i.elim0), h⟩
  | succ n ih =>
    obtain ⟨t₁, κ₁, e, h₁⟩ := step 0 t' κ h
    obtain ⟨t₂, κ₂, e', h₂⟩ := ih (fun i => y i.succ) (fun i => step i.succ) h₁
    refine ⟨t₂, κ₂, ?_, h₂⟩
    simp only [Common.each, evR_codeBind, e, e', evR_pure]
    exact congrArg (fun y => ((y, t₂), κ₂)) (Fin.cons_self_tail y)
theorem eval_each {n : ℕ} {ans : Answers slots Γ} {f : Fin n → Code slots Γ α} (y : Fin n → α) (W : Op slots Γ → Prop)
    (step : ∀ i t, eval ans (f i t) = (y i, t) ∧ ∀ x ∈ asked ans (f i t), W x) (t : Shade slots Γ) :
    eval ans (Common.each n f t) = (y, t) ∧ ∀ x ∈ asked ans (Common.each n f t), W x := by
  induction n with
  | zero => exact ⟨congrArg (·, t) (funext fun i => i.elim0), nofun⟩
  | succ n ih =>
    have e := ih (fun i => y i.succ) fun i => step i.succ
    simp only [Common.each, eval_codeBind, asked_codeBind, (step 0 t).1, e.1, eval_codePure, asked_codePure, List.nil_append, List.mem_append]
    exact ⟨congrArg (·, t) (Fin.cons_self_tail y), fun x m => m.elim (e.2 x) ((step 0 t).2 x)⟩
/-- What a step on one keeper gives. -/
def Kept (A : Mat) (s : Pair) (c : Cells slots Γ) (i : Γ.Party) (k : Keeper slots Γ) (key : Option Pair) (r : (α × Keeper slots Γ) × Shade slots Γ)
    (l : Trace slots Γ × Written slots Γ) (r' : (α × Named.Keeper slots Γ) × Shade slots Γ) (κ : Named.Deep slots Γ) : Prop :=
  r.1.1 = r'.1.1 ∧ r'.1.2 = r.1.2.map (After.read (held A s c)) ∧ Tidy i r.1.2 ∧ ((∀ pid, k.pools pid = none) → ∀ pid, r.1.2.pools pid = none) ∧
    κ.1.key = key ∧ Low s c r.2 l.1 l.2 r'.2 κ
theorem stepAt {σ : State slots Γ} {φ : Front.State slots Γ} {l} (u : Upper A s c σ φ κ.1.key) (i : Γ.Party)
    {x : Keeper slots Γ → Code slots Γ (α × Keeper slots Γ)} {y : Named.Keeper slots Γ → Named.Code slots Γ (α × Named.Keeper slots Γ)}
    (h : Le A s c (x (σ.keepers i) t) l (y ((σ.keepers i).map (After.read (held A s c))) t') κ (Kept A s c i (σ.keepers i) κ.1.key)) :
    Le A s c (σ.at i x t) l (Named.stepAt φ i y t') κ fun r l r' κ => r.1.1 = r'.1.1 ∧ r.1.2.attempts = σ.attempts ∧ r'.1.2.attempts = φ.attempts ∧
      Rel A s c (r.1.2, r.2) l (r'.1.2, r'.2) κ := by
  unfold State.at Named.stepAt
  rw [u.keepers]
  refine map (h.mono fun r l r' κ _ ⟨a, b, d, e, f, g⟩ => ⟨a, rfl, rfl, ?_, g⟩)
  have := u.at A i d fun n => e ((u.idle n).2.2 i)
  rw [u.keepers, ← b, ← f] at this; exact this
end Ogive.Pairs.Sym.Fit.Block
