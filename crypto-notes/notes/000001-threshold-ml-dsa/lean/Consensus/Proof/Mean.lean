import Consensus.Statement.Keys
/-! Means over the results of closed programs, and the rules for running one program under another. -/
noncomputable section
namespace Consensus
open Common Classical
open scoped ENNReal

variable {Q Q' Q'' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

@[simp] theorem pure_eq (a : α) : (pure a : Prog Q R α) = .ret a := rfl
@[simp] theorem bind_eq (p : Prog Q R α) (f : α → Prog Q R β) : p >>= f = p.bind f := rfl
@[simp] theorem map_eq (f : α → β) (p : Prog Q R α) : f <$> p = p.bind fun a => .ret (f a) := rfl
@[simp] theorem ret_bind (a : α) (f : α → Prog Q R β) : (Prog.ret a).bind f = f a := rfl
@[simp] theorem draw_bind {γ : Type} (p : PMF γ) (k : γ → Prog Q R α) (f : α → Prog Q R β) :
    (Prog.draw p k).bind f = .draw p fun b => (k b).bind f := rfl
@[simp] theorem ask_bind (x : Q) (k : R x → Prog Q R α) (f : α → Prog Q R β) :
    (Prog.ask x k).bind f = .ask x fun r => (k r).bind f := rfl
@[simp] theorem serve_ret (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (a : α) (s : σ) :
    (Prog.ret a : Prog Q R α).serve h s = .ret (a, s) := rfl
@[simp] theorem serve_draw {γ : Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : PMF γ) (k : γ → Prog Q R α) (s : σ) :
    (Prog.draw p k).serve h s = .draw p fun b => (k b).serve h s := rfl
@[simp] theorem serve_ask (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (k : R x → Prog Q R α) (s : σ) :
    (Prog.ask x k).serve h s = (h x s).bind fun r => (k r.1).serve h r.2 := rfl
@[simp] theorem call_eq (x : Q) : (call x : Prog Q R (R x)) = .ask x .ret := rfl
@[simp] theorem sample_eq (p : PMF β) : (sample p : Prog Q R β) = .draw p .ret := rfl

theorem bind_assoc' {γ : Type} (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp [ih]
  | ask x k ih => simp [ih]
@[simp] theorem bind_ret (p : Prog Q R α) : p.bind .ret = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp [ih]
  | ask x k ih => simp [ih]
theorem serve_bind (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p.bind f).serve h s = (p.serve h s).bind fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp [ih]
  | ask x k ih => simp [ih, bind_assoc']

theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p.bind f) := by
  induction p with
  | ret a => exact hf a hp
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ih
/-- An invariant of the host holds at the end of a run. -/
theorem leaves_serve {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (step : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (p : Prog Q R α) (s : σ) (hs : I s) :
    Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw p k ih => exact fun b => ih b s hs
  | ask x k ih => exact leaves_bind (step x s hs) fun r hr => ih r.1 r.2 hr
/-- The same for a host that is itself served by a second host. -/
theorem leaves_serve₂ {I : σ → τ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {g : (x : Q') → τ → Prog Q'' R'' (R' x × τ)}
    (step : ∀ x s t, I s t → Leaves (fun r => I r.1.2 r.2) ((h x s).serve g t)) (p : Prog Q R α) (s : σ) (t : τ)
    (hs : I s t) : Leaves (fun r => I r.1.2 r.2) ((p.serve h s).serve g t) := by
  induction p generalizing s t with
  | ret a => exact hs
  | draw p k ih => exact fun b => ih b s t hs
  | ask x k ih =>
    rw [serve_ask, serve_bind]
    exact leaves_bind (step x s t hs) fun r hr => ih r.1.1 r.1.2 r.2 hr

/-- The mean of f over the results of a closed program. -/
def ex : Closed α → (α → ℝ≥0∞) → ℝ≥0∞
  | .ret a, f => f a
  | .draw p k, f => ∑' b, p b * ex (k b) f
  | .ask x _, _ => x.elim
@[simp] theorem ex_ret (a : α) (f : α → ℝ≥0∞) : ex (.ret a) f = f a := rfl
@[simp] theorem ex_draw {γ : Type} (p : PMF γ) (k : γ → Closed α) (f : α → ℝ≥0∞) :
    ex (.draw p k) f = ∑' b, p b * ex (k b) f := rfl
theorem ex_bind (p : Closed α) (k : α → Closed β) (f : β → ℝ≥0∞) : ex (p.bind k) f = ex p fun a => ex (k a) f := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp [ih]
  | ask x k ih => exact x.elim
theorem ex_le_of_leaves {P : α → Prop} {p : Closed α} (hp : Leaves P p) {f g : α → ℝ≥0∞} (h : ∀ a, P a → f a ≤ g a) :
    ex p f ≤ ex p g := by
  induction p with
  | ret a => exact h a hp
  | draw p k ih => exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b (hp b)
  | ask x k ih => exact x.elim
theorem ex_mono (p : Closed α) {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : ex p f ≤ ex p g :=
  ex_le_of_leaves (leaves_true p) fun a _ => h a
@[simp] theorem ex_const (p : Closed α) (c : ℝ≥0∞) : ex p (fun _ => c) = c := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp [ih, ENNReal.tsum_mul_right]
  | ask x k ih => exact x.elim
theorem ex_le_const {p : Closed α} {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, f a ≤ c) : ex p f ≤ c :=
  (ex_mono p h).trans (ex_const p c).le
theorem ex_add (p : Closed α) (f g : α → ℝ≥0∞) : ex p (fun a => f a + g a) = ex p f + ex p g := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp [ih, mul_add, ENNReal.tsum_add]
  | ask x k ih => exact x.elim
theorem ex_sum {ι : Type} (s : Finset ι) (p : Closed α) (f : ι → α → ℝ≥0∞) :
    ex p (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, ex p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ex_add, ih]
theorem ex_tsum {γ : Type} (w : γ → ℝ≥0∞) (p : Closed α) (f : γ → α → ℝ≥0∞) :
    ex p (fun a => ∑' c, w c * f c a) = ∑' c, w c * ex p (f c) := by
  induction p with
  | ret a => rfl
  | draw p k ih =>
    simp only [ex_draw, ih, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    congr 1; ext c; congr 1; ext b; ring
  | ask x k ih => exact x.elim

/-- One if the proposition holds, else zero. -/
def ind (P : Prop) : ℝ≥0∞ := if P then 1 else 0
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> simp
theorem ind_mono {P P' : Prop} (h : P → P') : ind P ≤ ind P' := by
  unfold ind; by_cases hp : P
  · simp [hp, h hp]
  · simp [hp]
theorem ind_true {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := if_neg h

theorem law_closed (p : Closed α) (f : α → ℝ≥0∞) : ∑' a, Env.closed.law p a * f a = ex p f := by
  have key : ∀ (p : Closed α), ∑' a, ((lawWith Env.closed.answer p ()).map Prod.fst) a * f a = ex p f := by
    intro p
    induction p with
    | ret a =>
      simp only [lawWith, PMF.pure_map, ex_ret]
      rw [tsum_eq_single a]
      · simp
      · intro b hb; simp [PMF.pure_apply, hb]
    | draw p k ih =>
      simp only [lawWith, PMF.map_bind, PMF.bind_apply, ex_draw, ← ih, ← ENNReal.tsum_mul_right,
        ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      congr 1; ext c; congr 1; ext b; ring
    | ask x k ih => exact x.elim
  rw [← key p]
  have : Env.closed.law p = (lawWith Env.closed.answer p ()).map Prod.fst := PMF.pure_bind _ _
  rw [this]
theorem chance_eq (p : Closed Prop) : chance p = (ex p ind).toReal := by
  unfold chance Env.Pr
  rw [← law_closed, tsum_eq_single True]
  · simp [ind]
  · intro b hb
    have : ¬ b := fun h => hb (eq_true h)
    simp [ind, this]
theorem ex_ind_ne_top (p : Closed α) (P : α → Prop) : ex p (fun a => ind (P a)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (ex_le_const fun _ => ind_le_one _)
theorem chance_map (P : α → Prop) (p : Closed α) : chance (P <$> p) = (ex p fun a => ind (P a)).toReal := by
  rw [chance_eq, map_eq, ex_bind]; rfl
/-- Each result in the support meets what all results meet. -/
theorem of_support {P : α → Prop} {p : Closed α} (hp : Leaves P p) {a : α} (ha : a ∈ (Env.closed.law p).support) :
    P a := by
  by_contra hn
  have h0 : ex p (fun b => ind (b = a)) ≤ ex p fun _ => 0 :=
    ex_le_of_leaves hp fun b hb => (ind_false (P := b = a) fun e => hn (e ▸ hb)).le
  rw [ex_const, ← law_closed, tsum_eq_single a (fun b hb => by simp [ind, hb])] at h0
  simp [ind] at h0
  exact ha h0

end Consensus
