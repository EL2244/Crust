import Flurry.Statement.Vectors
import Flurry.Proof.Base.Plan
import Common.Prog
import Common.Basic
import Common.Oracle
import Common.Dist
import Common.Tools.Mean
import Common.Laws
/-! # Runs of a program against a game that keeps a state, and relations between two such runs -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {Q Z α β σ τ : Type} {R : Q → Type} {V : Z → Type}

/-- A game answers each call by a distribution on the reply and the next state. -/
abbrev Kernel (R : Q → Type) (σ : Type) := (x : Q) → σ → PMF (R x × σ)
/-- Runs a program against a game. -/
def run (h : Kernel R σ) : Prog Q R α → σ → PMF (α × σ)
  | .ret a, s => .pure (a, s)
  | .draw p k, s => p.bind fun b => run h (k b) s
  | .ask x k, s => (h x s).bind fun r => run h (k r.1) r.2
section
variable (h : Kernel R σ)
@[simp] theorem run_ret (a : α) (s : σ) : run h (.ret a) s = .pure (a, s) := rfl
@[simp] theorem run_pure (a : α) (s : σ) : run h (pure a) s = .pure (a, s) := rfl
@[simp] theorem run_draw (p : PMF β) (k : β → Prog Q R α) (s : σ) :
    run h (.draw p k) s = p.bind fun b => run h (k b) s := rfl
@[simp] theorem run_ask (x : Q) (k : R x → Prog Q R α) (s : σ) :
    run h (.ask x k) s = (h x s).bind fun r => run h (k r.1) r.2 := rfl
theorem run_bind' (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    run h (p.bind f) s = (run h p s).bind fun r => run h (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_bind (a, s) fun r => run h (f r.1) r.2).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b s)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact (congrArg (h x s).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind ..).symm
@[simp] theorem run_bind (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    run h (p >>= f) s = (run h p s).bind fun r => run h (f r.1) r.2 := run_bind' h p f s
@[simp] theorem run_map (f : α → β) (p : Prog Q R α) (s : σ) :
    run h (f <$> p) s = (run h p s).map fun r => (f r.1, r.2) := by
  rw [map_eq_pure_bind, run_bind]; rfl
@[simp] theorem run_sample (p : PMF α) (s : σ) : run h (sample p) s = p.map (·, s) := rfl
@[simp] theorem run_call (x : Q) (s : σ) : run h (call x) s = h x s := PMF.bind_pure _
end

/-! ## H beside a game -/
/-- The hash as a game whose state is the lazy table. -/
def hashing : Kernel (fun _ : Bytes => Out) (Bytes → Option Out) := fun y T => match T y with
  | some o => .pure (o, T)
  | none => (unif Out).map fun o => (o, update T y (some o))
theorem law_eq_run (p : P α) (T : Bytes → Option Out) : law p T = (run hashing p T).map Prod.fst := by
  induction p generalizing T with
  | ret a => simp [law, PMF.pure_map]
  | draw q k ih => simp only [law, run_draw, PMF.map_bind, ih]
  | ask x k ih =>
    rw [run_ask, law, hashing]
    cases T x with
    | some o => simp [ih]
    | none => simp only [PMF.bind_map, PMF.map_bind, ih]; rfl
/-- The hash and the game h, each on its own part of the state. -/
def both (h : Kernel R σ) : Kernel (Two (fun _ : Bytes => Out) R) ((Bytes → Option Out) × σ)
  | .inl y, s => (hashing y s.1).map fun r => (r.1, r.2, s.2)
  | .inr x, s => (h x s.2).map fun r => (r.1, s.1, r.2)
/-- The host that passes the side calls on and samples the calls of the game. -/
def passing (h : Kernel R σ) : (c : Z ⊕ Q) → σ → Prog Z V (Two V R c × σ)
  | .inl y, s => (·, s) <$> call y
  | .inr x, s => sample (h x s)
theorem beside_eq (h : Kernel R σ) (p : Beside R α) (s : σ) : beside h p s = Prod.fst <$> p.serve (passing h) s := by
  unfold beside; congr 2; funext c s; cases c <;> rfl
theorem run_passing (h : Kernel R σ) (p : Beside R α) (s : σ) (T : Bytes → Option Out) :
    run hashing (p.serve (passing h) s) T = (run (both h) p (T, s)).map fun r => ((r.1, r.2.2), r.2.1) := by
  induction p generalizing s T with
  | ret a => simp [Prog.serve, PMF.pure_map]
  | draw q k ih => simp only [Prog.serve, run_draw, PMF.map_bind, ih]
  | ask x k ih =>
    rw [Prog.serve, run_bind', run_ask, PMF.map_bind]
    cases x with
    | inl y => simp only [passing, both, run_map, run_call, PMF.bind_map, ih]; rfl
    | inr x => simp only [passing, both, run_sample, PMF.bind_map, ih]; rfl
theorem law_beside (h : Kernel R σ) (p : Beside R α) (s : σ) (T : Bytes → Option Out) :
    law (beside h p s) T = (run (both h) p (T, s)).map Prod.fst := by
  rw [law_eq_run, beside_eq, run_map, run_passing, PMF.map_comp, PMF.map_comp]; rfl
/-- The side calls, answered by a fixed oracle. -/
def side (g : (z : Z) → V z) : (c : Z ⊕ Q) → Prog Q R (Two V R c) | .inl z => pure (g z) | .inr x => call x
theorem fixed_bind' (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    Common.fixed g (p.bind f) = (Common.fixed g p).bind fun a => Common.fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => Common.fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
theorem fixed_passing (g : (z : Z) → V z) (h : Kernel R σ) (p : Prog (Z ⊕ Q) (Two V R) α) (s : σ) :
    Common.fixed g (p.serve (passing h) s) = run h (p.via (side g)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b s)
  | ask x k ih =>
    rw [Prog.serve, Prog.via, fixed_bind', run_bind']
    cases x with
    | inl z => simp only [passing, side, run_pure, PMF.pure_bind]; exact (PMF.pure_bind _ _).trans (ih _ s)
    | inr x => simp only [side, run_call, ← ih]; exact congrArg (PMF.bind · _) (PMF.bind_pure _)

/-! ## Means of runs -/
/-- The mean of fin at the end of a run. -/
def worth (h : Kernel R σ) (fin : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) : ℝ≥0∞ := mean (run h p s) fun r => fin r.1 r.2
section
variable (h : Kernel R σ) (fin : α → σ → ℝ≥0∞)
@[simp] theorem worth_ret (a : α) (s : σ) : worth h fin (.ret a) s = fin a s := mean_pure _ _
@[simp] theorem worth_draw (p : PMF β) (k : β → Prog Q R α) (s : σ) :
    worth h fin (.draw p k) s = mean p fun b => worth h fin (k b) s := mean_bind _ _ _
@[simp] theorem worth_ask (x : Q) (k : R x → Prog Q R α) (s : σ) :
    worth h fin (.ask x k) s = mean (h x s) fun r => worth h fin (k r.1) r.2 := mean_bind _ _ _
theorem worth_le {c : ℝ≥0∞} (hf : ∀ a s, fin a s ≤ c) (p : Prog Q R α) (s : σ) : worth h fin p s ≤ c :=
  mean_le _ fun _ _ => hf _ _
end
/-- A host over a game is a game. -/
def served {Q' : Type} {R' : Q' → Type} (h : Kernel R' τ) (g : (x : Q) → σ → Prog Q' R' (R x × σ)) : Kernel R (σ × τ) :=
  fun x s => (run h (g x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
theorem worth_serve {Q' : Type} {R' : Q' → Type} (h : Kernel R' τ) (g : (x : Q) → σ → Prog Q' R' (R x × σ))
    (fin : α × σ → τ → ℝ≥0∞) (p : Prog Q R α) (s : σ) (t : τ) :
    worth h fin (p.serve g s) t = worth (served h g) (fun a r => fin (a, r.1) r.2) p (s, t) := by
  induction p generalizing s t with
  | ret a => simp [Prog.serve]
  | draw q k ih => simp only [Prog.serve, worth_draw, ih]
  | ask x k ih =>
    rw [Prog.serve, worth_ask, served, mean_map, worth, run_bind', mean_bind]
    exact congrArg _ (funext fun r => ih ..)
theorem worth_map (h : Kernel R σ) (fin : β → σ → ℝ≥0∞) (f : α → β) (p : Prog Q R α) (s : σ) :
    worth h fin (f <$> p) s = worth h (fun a => fin (f a)) p s := by
  rw [worth, run_map, mean_map]; rfl
theorem law_sample (p : PMF β) (f : β → P α) (T : Bytes → Option Out) (a : α) :
    law (sample p >>= f) T a = mean p fun b => law (f b) T a := PMF.bind_apply ..
/-- The chance that a program beside a game accepts. -/
theorem law_beside_true (h : Kernel R σ) (p : Beside R Prop) (s : σ) (T : Bytes → Option Out) :
    law (beside h p s) T True = worth (both h) (fun a _ => ind a) p (T, s) := by
  rw [law_beside, ← mean_ind_true, mean_map]; rfl
variable {h : Kernel R σ} {h' : Kernel R τ} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
/-- Each call keeps the relation. -/
def Keeps (Rel : σ → τ → Prop) (h : Kernel R σ) (h' : Kernel R τ) (c d : Q → ℝ≥0∞) : Prop :=
  ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t → (∀ r, F r ≤ 1) →
    (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → mean (h x s) F ≤ c x * mean (h' x t) F' + d x
/-- A relation that each call keeps, with the factor c and the term d at each marked call. -/
theorem worth_le_marked (Rel : σ → τ → Prop) (mark : Q → Bool) (c d : ℝ≥0∞) (hc : 1 ≤ c)
    (step : Keeps Rel h h' (fun x => if mark x then c else 1) fun x => if mark x then d else 0)
    (one : ∀ a s, fin a s ≤ 1) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t) (p : Prog Q R α) :
    ∀ n s t, Law.Calls mark p n → Rel s t → worth h fin p s ≤ c ^ n * (worth h' fin' p t + n * d) := by
  induction p with
  | ret a =>
    intro n s t _ r
    simpa using (last a s t r).trans (le_self_add.trans (le_mul_of_one_le_left' (one_le_pow₀ hc)))
  | draw q k ih =>
    intro n s t hn r
    rw [worth_draw, worth_draw, ← mean_const q (n * d), ← mean_add, ← mean_mul]
    exact mean_mono q fun b hb => ih b n s t (hn b hb) r
  | ask x k ih =>
    intro n s t hn r
    have := step x s t (fun y => worth h fin (k y.1) y.2)
      (fun y => c ^ (n - (mark x).toNat) * (worth h' fin' (k y.1) y.2 + (n - (mark x).toNat : ℕ) * d)) r
      (fun y => worth_le h fin one _ _) fun y s' t' r' => ih y _ s' t' (hn.2 y) r'
    rw [mean_mul, mean_add, mean_const] at this
    rw [worth_ask, worth_ask]
    refine this.trans ?_
    have h1 := hn.1
    cases hm : mark x with
    | false => simp [hm]
    | true =>
      simp only [hm, Bool.toNat_true, if_true] at h1 ⊢
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [← mul_assoc, ← pow_succ', add_mul (m : ℝ≥0∞), one_mul, ← add_assoc, mul_add _ _ d]
      exact add_le_add le_rfl (le_mul_of_one_le_left' (one_le_pow₀ hc))
/-- A relation that each call keeps, with no loss. -/
theorem worth_le_of_rel (Rel : σ → τ → Prop) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → mean (h x s) F ≤ mean (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → worth h fin p s ≤ worth h' fin' p t := by
  induction p with
  | ret a => intro s t r; simpa using last a s t r
  | draw q k ih => intro s t r; simpa using mean_mono q fun b _ => ih b s t r
  | ask x k ih => intro s t r; simpa using step x s t _ _ r fun y s' t' r' => ih y s' t' r'
/-- The same for equal means. -/
theorem worth_eq_of_rel (Rel : σ → τ → Prop) (last : ∀ a s t, Rel s t → fin a s = fin' a t)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t →
      (∀ r s' t', Rel s' t' → F (r, s') = F' (r, t')) → mean (h x s) F = mean (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → worth h fin p s = worth h' fin' p t := by
  induction p with
  | ret a => intro s t r; simpa using last a s t r
  | draw q k ih => intro s t r; simpa using mean_congr q fun b _ => ih b s t r
  | ask x k ih => intro s t r; simpa using step x s t _ _ r fun y s' t' r' => ih y s' t' r'
/-- A state of the first game stands for a distribution of states of the second, on the states that meet I. -/
theorem worth_couple (I : σ → Prop) (C : σ → PMF τ) (last : ∀ a s, I s → fin a s = mean (C s) (fin' a))
    (keep : ∀ x s, I s → ∀ r ∈ (h x s).support, I r.2)
    (step : ∀ x s (F : R x × τ → ℝ≥0∞), I s →
      mean (h x s) (fun r => mean (C r.2) fun t => F (r.1, t)) = mean (C s) fun t => mean (h' x t) F)
    (p : Prog Q R α) : ∀ s, I s → worth h fin p s = mean (C s) (worth h' fin' p) := by
  induction p with
  | ret a => intro s i; rw [worth_ret, last a s i]; exact congrArg _ (funext fun t => (worth_ret ..).symm)
  | draw q k ih =>
    intro s i
    rw [worth_draw, mean_congr q fun b _ => ih b s i, mean_comm]
    exact congrArg _ (funext fun t => (worth_draw ..).symm)
  | ask x k ih =>
    intro s i
    rw [worth_ask, mean_congr _ fun r hr => ih r.1 r.2 (keep x s i r hr), step x s (fun r => worth h' fin' (k r.1) r.2) i]
    exact congrArg _ (funext fun t => (worth_ask ..).symm)
/-- A step of the games is a step beside the hash, with equal tables. -/
theorem both_le {Rel : σ → τ → Prop}
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → mean (h x s) F ≤ mean (h' x t) F') :
    ∀ x s t (F : _ → ℝ≥0∞) (F' : _ → ℝ≥0∞), (s.1 = t.1 ∧ Rel s.2 t.2) →
      (∀ r s' t', (s'.1 = t'.1 ∧ Rel s'.2 t'.2) → F (r, s') ≤ F' (r, t')) →
      mean (both h x s) F ≤ mean (both h' x t) F' := by
  rintro (y | x) ⟨T, s⟩ ⟨_, t⟩ F F' ⟨rfl, r⟩ hF
  · simp only [both, mean_map]; exact mean_mono _ fun a _ => hF _ _ _ ⟨rfl, r⟩
  · simp only [both, mean_map]; exact step x s t _ _ r fun a s' t' r' => hF _ _ _ ⟨rfl, r'⟩
end Flurry
