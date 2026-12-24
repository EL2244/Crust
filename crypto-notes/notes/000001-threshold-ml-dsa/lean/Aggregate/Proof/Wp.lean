import Aggregate.Statement
/-! Expected values of closed programs, and the laws of `serve` that the reductions use. -/
noncomputable section
namespace Aggregate
open Classical Common Function
open scoped ENNReal
variable {Q Q' Q'' α β σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

/-! ## Programs -/
@[simp] theorem bind_eq (p : Prog Q R α) (f : α → Prog Q R β) : (p >>= f) = p.bind f := rfl
@[simp] theorem pure_eq (a : α) : (pure a : Prog Q R α) = .ret a := rfl
@[simp] theorem map_eq (f : α → β) (p : Prog Q R α) : (f <$> p) = p.bind fun a => .ret (f a) := rfl
@[simp] theorem ret_bind (a : α) (f : α → Prog Q R β) : (Prog.ret a).bind f = f a := rfl
@[simp] theorem sample_bind (μ : PMF α) (f : α → Prog Q R β) : (sample μ).bind f = .draw μ f := rfl
@[simp] theorem call_bind (x : Q) (f : R x → Prog Q R β) : (call x).bind f = .ask x f := rfl
@[simp] theorem draw_bind (μ : PMF σ) (k : σ → Prog Q R α) (f : α → Prog Q R β) :
    (Prog.draw μ k).bind f = .draw μ fun b => (k b).bind f := rfl
@[simp] theorem ask_bind (x : Q) (k : R x → Prog Q R α) (f : α → Prog Q R β) :
    (Prog.ask x k).bind f = .ask x fun b => (k b).bind f := rfl
@[simp] theorem bind_assoc' (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R σ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | draw μ k ih => simp [ih]
  | ask x k ih => simp [ih]
@[simp] theorem bind_ret (p : Prog Q R α) : p.bind .ret = p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => simp [ih]
  | ask x k ih => simp [ih]

@[simp] theorem serve_ret (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (a : α) (s : σ) :
    (Prog.ret a).serve h s = .ret (a, s) := rfl
@[simp] theorem serve_draw (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (μ : PMF β) (k : β → Prog Q R α) (s : σ) :
    (Prog.draw μ k).serve h s = .draw μ fun b => (k b).serve h s := rfl
@[simp] theorem serve_ask (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (k : R x → Prog Q R α) (s : σ) :
    (Prog.ask x k).serve h s = (h x s).bind fun r => (k r.1).serve h r.2 := rfl
@[simp] theorem serve_sample (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (μ : PMF β) (s : σ) :
    (sample μ : Prog Q R β).serve h s = .draw μ fun b => .ret (b, s) := rfl
@[simp] theorem serve_call (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (s : σ) :
    (call x : Prog Q R (R x)).serve h s = h x s := by
  show (h x s).bind (fun r => .ret (r.1, r.2)) = _
  simp
@[simp] theorem serve_bind (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p.bind f).serve h s = (p.serve h s).bind fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw μ k ih => simp [ih]
  | ask x k ih => simp [ih]
@[simp] theorem serve_inside (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Closed α) (s : σ) :
    (inside p : Prog Q R α).serve h s = (inside p).bind fun a => .ret (a, s) := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact x.elim
@[simp] theorem inside_closed (p : Closed α) : (inside p : Closed α) = p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => exact x.elim

/-- Two hosts, one behind the other, as one host. -/
def behind (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (g : (x : Q') → σ' → Prog Q'' R'' (R' x × σ')) (x : Q)
    (s : σ × σ') : Prog Q'' R'' (R x × (σ × σ')) :=
  ((h x s.1).serve g s.2).bind fun r => .ret (r.1.1, r.1.2, r.2)
theorem serve_serve (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (g : (x : Q') → σ' → Prog Q'' R'' (R' x × σ'))
    (p : Prog Q R α) (s : σ) (t : σ') :
    (p.serve h s).serve g t = (p.serve (behind h g) (s, t)).bind fun r => .ret ((r.1, r.2.1), r.2.2) := by
  induction p generalizing s t with
  | ret a => rfl
  | draw μ k ih => simp [ih]
  | ask x k ih => simp [ih, behind]

/-! ## Counts of calls -/
theorem calls_mono {o : Q → Bool} {p : Prog Q R α} {a b : ℕ} (h : p.Calls o a) (hab : a ≤ b) : p.Calls o b := by
  induction p generalizing a b with
  | ret a => trivial
  | draw μ k ih => exact fun x => ih x (h x) hab
  | ask x k ih => exact ⟨h.1.trans hab, fun r => ih r (h.2 r) (by omega)⟩
theorem calls_bind {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (h : p.Calls o a)
    (hf : ∀ x, (f x).Calls o b) : (p.bind f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact calls_mono (hf x) (by omega)
  | draw μ k ih => exact fun x => ih x (h x)
  | ask x k ih => exact ⟨h.1.trans (by omega), fun r => calls_mono (ih r (h.2 r)) (by have := h.1; omega)⟩
theorem calls_inside (o : Q → Bool) (p : Closed α) : (inside p : Prog Q R α).Calls o 0 := by
  induction p with
  | ret a => trivial
  | draw μ k ih => exact ih
  | ask x k ih => exact x.elim
theorem calls_serve {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Calls o' (o x).toNat) {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) (s : σ) :
    (p.serve h s).Calls o' n := by
  induction p generalizing s n with
  | ret a => trivial
  | draw μ k ih => exact fun x => ih x (hp x) s
  | ask x k ih =>
    exact calls_mono (calls_bind (hh x s) fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)

/-! ## Expected values -/
/-- The expected value of `f` at the result of a closed program. -/
def wp : Closed α → (α → ℝ≥0∞) → ℝ≥0∞
  | .ret a, f => f a
  | .draw μ k, f => ∑' b, μ b * wp (k b) f
  | .ask x _, _ => x.elim
/-- One for a true proposition, else zero. -/
def ind (P : Prop) : ℝ≥0∞ := if P then 1 else 0
@[simp] theorem wp_ret (a : α) (f : α → ℝ≥0∞) : wp (.ret a) f = f a := rfl
@[simp] theorem wp_draw (μ : PMF β) (k : β → Closed α) (f : α → ℝ≥0∞) :
    wp (.draw μ k) f = ∑' b, μ b * wp (k b) f := rfl
@[simp] theorem wp_sample (μ : PMF β) (f : β → ℝ≥0∞) : wp (sample μ) f = ∑' b, μ b * f b := rfl
@[simp] theorem wp_bind (p : Closed α) (g : α → Closed β) (f : β → ℝ≥0∞) :
    wp (p.bind g) f = wp p fun a => wp (g a) f := by
  induction p with
  | ret a => rfl
  | draw μ k ih => simp [ih]
  | ask x k ih => exact x.elim
theorem wp_leaves {P : α → Prop} {p : Closed α} (hp : Leaves P p) {f g : α → ℝ≥0∞} (h : ∀ a, P a → f a ≤ g a) :
    wp p f ≤ wp p g := by
  induction p with
  | ret a => exact h a hp
  | draw μ k ih => exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b (hp b)
  | ask x k ih => exact x.elim
theorem wp_mono (p : Closed α) {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : wp p f ≤ wp p g := by
  induction p with
  | ret a => exact h a
  | draw μ k ih => exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b
  | ask x k ih => exact x.elim
theorem wp_const (p : Closed α) (c : ℝ≥0∞) : wp p (fun _ => c) = c := by
  induction p with
  | ret a => rfl
  | draw μ k ih => simp [ih, ENNReal.tsum_mul_right, μ.tsum_coe]
  | ask x k ih => exact x.elim
theorem wp_tsum {ι : Type} (p : Closed α) (c : ι → ℝ≥0∞) (f : ι → α → ℝ≥0∞) :
    wp p (fun a => ∑' i, c i * f i a) = ∑' i, c i * wp p (f i) := by
  induction p with
  | ret a => rfl
  | draw μ k ih =>
    simp only [wp_draw, ih, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun i => tsum_congr fun b => by ring
  | ask x k ih => exact x.elim
theorem wp_add (p : Closed α) (f g : α → ℝ≥0∞) : wp p (fun a => f a + g a) = wp p f + wp p g := by
  induction p with
  | ret a => rfl
  | draw μ k ih => simp [ih, mul_add, ENNReal.tsum_add]
  | ask x k ih => exact x.elim
theorem wp_sum {ι : Type} (s : Finset ι) (p : Closed α) (f : ι → α → ℝ≥0∞) :
    wp p (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, wp p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [wp_const]
  | insert i s hi ih => simp [Finset.sum_insert hi, wp_add, ih]
theorem wp_comm (p : Closed α) (q : Closed β) (f : α → β → ℝ≥0∞) :
    wp p (fun a => wp q (f a)) = wp q fun b => wp p fun a => f a b := by
  induction p with
  | ret a => rfl
  | draw μ k ih => simp [ih, wp_tsum]
  | ask x k ih => exact x.elim
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> simp
theorem ind_mono {P P' : Prop} (h : P → P') : ind P ≤ ind P' := by
  unfold ind; split_ifs <;> simp_all
theorem ind_true {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := if_neg h
theorem wp_le_one (p : Closed α) {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : wp p f ≤ 1 :=
  (wp_mono p h).trans (wp_const p 1).le
theorem wp_ind_ne_top (p : Closed Prop) : wp p ind ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (wp_le_one p ind_le_one)

theorem chance_eq (p : Closed Prop) : chance p = (wp p ind).toReal := by
  have : ∀ p : Closed Prop, ((lawWith Env.closed.answer p ()).map Prod.fst) True = wp p ind := by
    intro p
    induction p with
    | ret a => simp [lawWith, PMF.pure_map, ind, eq_comm]
    | draw μ k ih => simp only [lawWith, PMF.map_bind, PMF.bind_apply, ih, wp_draw]
    | ask x k ih => exact x.elim
  unfold chance Env.Pr Env.law
  rw [← this p]
  congr 2
  exact PMF.pure_bind _ _

/-- A permutation keeps the uniform distribution. -/
theorem unif_perm [Fintype α] [Nonempty α] (e : Equiv.Perm α) (f : α → ℝ≥0∞) :
    ∑' a, unif α a * f (e a) = ∑' a, unif α a * f a := by
  simp only [PMF.uniformOfFintype_apply]
  exact e.tsum_eq fun a => (Fintype.card α : ℝ≥0∞)⁻¹ * f a

/-- One of `n` independent runs may be made again. -/
theorem wp_each_update {n : ℕ} (p : Closed α) (u : Fin n) (f : (Fin n → α) → ℝ≥0∞) :
    wp p (fun a => wp (each n fun _ => p) fun v => f (update v u a)) = wp (each n fun _ => p) f := by
  induction n with
  | zero => exact u.elim0
  | succ n ih =>
    simp only [each, bind_eq, pure_eq, wp_bind, wp_ret]
    refine Fin.cases ?_ (fun i => ?_) u
    · simp only [Fin.update_cons_zero, wp_const]
    · rw [wp_comm]
      refine congrArg _ (funext fun b => ?_)
      simp only [← Fin.cons_update]
      exact ih i fun v => f (Fin.cons b v)

/-! ## Two hosts that answer alike until something bad happens -/
section Hosts
variable {h : (x : Q) → σ → Closed (R x × σ)} {h' : (x : Q) → σ' → Closed (R x × σ')}
theorem serve_bad {Bad : σ → Prop} (hb : ∀ x s, Bad s → Leaves (fun r => Bad r.2) (h x s)) (p : Prog Q R α)
    {f : α × σ → ℝ≥0∞} (hf : ∀ a t, Bad t → f (a, t) = 0) (s : σ) (hs : Bad s) : wp (p.serve h s) f = 0 := by
  induction p generalizing s with
  | ret a => exact hf a s hs
  | draw μ k ih => simp [ih _ s hs]
  | ask x k ih =>
    rw [serve_ask, wp_bind]
    exact le_antisymm ((wp_leaves (hb x s hs) fun r hr => (ih r.1 r.2 hr).le).trans (wp_const _ 0).le) zero_le
theorem serve_le {Rel : σ → σ' → Prop} {Bad : σ → Prop} (hb : ∀ x s, Bad s → Leaves (fun r => Bad r.2) (h x s))
    (step : ∀ x s s', Rel s s' → ∀ g g', (∀ a t, Bad t → g (a, t) = 0) →
      (∀ a t t', Rel t t' → g (a, t) ≤ g' (a, t')) → wp (h x s) g ≤ wp (h' x s') g')
    (p : Prog Q R α) {f : α × σ → ℝ≥0∞} {f' : α × σ' → ℝ≥0∞} (hf0 : ∀ a t, Bad t → f (a, t) = 0)
    (hf : ∀ a t t', Rel t t' → f (a, t) ≤ f' (a, t')) (s : σ) (s' : σ') (hs : Rel s s') :
    wp (p.serve h s) f ≤ wp (p.serve h' s') f' := by
  induction p generalizing s s' with
  | ret a => exact hf a s s' hs
  | draw μ k ih => exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b s s' hs
  | ask x k ih =>
    rw [serve_ask, serve_ask, wp_bind, wp_bind]
    exact step x s s' hs _ _ (fun a t ht => serve_bad hb _ hf0 t ht) fun a t t' ht => ih a t t' ht
end Hosts
end Aggregate
