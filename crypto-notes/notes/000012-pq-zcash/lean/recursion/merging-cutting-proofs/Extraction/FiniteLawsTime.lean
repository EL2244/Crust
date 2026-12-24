import Mathlib
/-! Finite laws with an expected time. `loop` is 'repeat independent trials until P' (law: conditioning,
time: cost/Pr, justified by `loop_limit`). -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
namespace FiniteLaws
noncomputable abbrev U (α : Type) [Finite α] : Finset α := @univ α (Fintype.ofFinite α)
structure Comp (α : Type) [Finite α] where
  w : α → ℝ
  cost : ℝ
  w0 : ∀ a, 0 ≤ w a
  w1 : ∑ a ∈ U α, w a = 1
  c0 : 0 ≤ cost
/-- indicator -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0
lemma ind0 (p) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind1 (p) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_pos {p : Prop} (h : p) : ind p = 1 := if_pos h
lemma ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
@[simp] lemma ind_true : ind True = 1 := if_pos trivial
@[simp] lemma ind_false : ind False = 0 := if_neg id
lemma ind_and (p q) : ind (p ∧ q) = ind p * ind q := by by_cases p <;> by_cases q <;> simp [*]
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by by_cases p <;> by_cases q <;> simp_all
lemma ind_not (p) : ind (¬ p) = 1 - ind p := by by_cases p <;> simp [*]
lemma sum_ind {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (f : ι → ℝ) :
    ∑ i ∈ s, ind (p i) * f i = ∑ i ∈ s with p i, f i := by
  rw [sum_filter]; exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [h]
namespace Comp
variable {α β ι : Type} [Finite α] [Finite β] (c : Comp α)
noncomputable def E (f : α → ℝ) : ℝ := ∑ a ∈ U α, c.w a * f a
noncomputable def Pr (P : α → Prop) : ℝ := c.E fun a => ind (P a)
lemma E_eq [Fintype α] (f) : c.E f = ∑ a, c.w a * f a := by unfold E; rw [show U α = univ by ext; simp]
lemma E_mono' {f g} (h : ∀ a, c.w a ≠ 0 → f a ≤ g a) : c.E f ≤ c.E g := sum_le_sum fun a _ => by
  by_cases e : c.w a = 0
  · simp [e]
  · exact mul_le_mul_of_nonneg_left (h a e) (c.w0 a)
lemma E_mono {f g} (h : ∀ a, f a ≤ g a) : c.E f ≤ c.E g := c.E_mono' fun a _ => h a
lemma E_congr {f g} (h : ∀ a, f a = g a) : c.E f = c.E g := by rw [funext h]
@[simp] lemma E_const (x : ℝ) : (c.E fun _ => x) = x := by rw [E, ← sum_mul, c.w1, one_mul]
lemma E_nonneg {f} (h : ∀ a, 0 ≤ f a) : 0 ≤ c.E f := by simpa using c.E_mono (f := fun _ => 0) h
lemma E_le {f x} (h : ∀ a, f a ≤ x) : c.E f ≤ x := by simpa using c.E_mono (g := fun _ => x) h
lemma E_add (f g) : (c.E fun a => f a + g a) = c.E f + c.E g := by simp [E, mul_add, sum_add_distrib]
lemma E_sub (f g) : (c.E fun a => f a - g a) = c.E f - c.E g := by simp [E, mul_sub]
lemma E_mul (x : ℝ) (f) : (c.E fun a => x * f a) = x * c.E f := by
  simp only [E, mul_sum]; exact sum_congr rfl fun _ _ => by ring
lemma E_mul' (x : ℝ) (f) : (c.E fun a => f a * x) = c.E f * x := by simp only [mul_comm _ x, E_mul]
lemma E_sum {κ : Type*} (s : Finset κ) (f : κ → α → ℝ) : (c.E fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, c.E (f i) := by
  simp only [E, mul_sum]; exact sum_comm
lemma E_comm (d : Comp β) (f : α → β → ℝ) : (c.E fun a => d.E (f a)) = d.E fun b => c.E fun a => f a b := by
  simp only [E, mul_sum]; rw [sum_comm]; simp only [mul_left_comm]
lemma Pr0 (P) : 0 ≤ c.Pr P := c.E_nonneg fun _ => ind0 _
lemma Pr1 (P) : c.Pr P ≤ 1 := c.E_le fun _ => ind1 _
lemma Pr_mono {P Q : α → Prop} (h : ∀ a, P a → Q a) : c.Pr P ≤ c.Pr Q := c.E_mono fun a => ind_mono (h a)
lemma nonempty (c : Comp α) : Nonempty α := by
  by_contra h; rw [not_nonempty_iff] at h; simpa using c.w1
lemma E_ind_zero {P} (h : c.Pr P = 0) (f : α → ℝ) : (c.E fun a => ind (P a) * f a) = 0 :=
  sum_eq_zero fun a ha => by
    rw [← mul_assoc, (sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (c.w0 a) (ind0 _)).1 h a ha, zero_mul]

noncomputable def pure (a : α) : Comp α := ⟨fun b => ind (b = a), 0, fun _ => ind0 _, by simp [ind], le_rfl⟩
@[simp] lemma E_pure (a : α) (f) : (pure a).E f = f a := by simp [E, pure, ind]
@[simp] lemma cost_pure (a : α) : (pure a).cost = 0 := rfl
noncomputable def bind (k : α → Comp β) : Comp β :=
  ⟨fun b => c.E fun a => (k a).w b, c.cost + c.E fun a => (k a).cost, fun b => c.E_nonneg fun a => (k a).w0 b,
    by rw [← E_sum]; simp [Comp.w1], add_nonneg c.c0 (c.E_nonneg fun a => (k a).c0)⟩
@[simp] lemma E_bind (k : α → Comp β) (f) : (c.bind k).E f = c.E fun a => (k a).E f := by
  simp only [bind, E, sum_mul, mul_sum, mul_assoc]; exact sum_comm
@[simp] lemma cost_bind (k : α → Comp β) : (c.bind k).cost = c.cost + c.E fun a => (k a).cost := rfl
noncomputable def map (g : α → β) : Comp β := c.bind fun a => pure (g a)
@[simp] lemma E_map (g : α → β) (f) : (c.map g).E f = c.E fun a => f (g a) := by simp [map]
@[simp] lemma cost_map (g : α → β) : (c.map g).cost = c.cost := by simp [map]
/-- the same law at a stated time (a primitive step) -/
noncomputable def time (t : ℝ) : Comp α := ⟨c.w, max t 0, c.w0, c.w1, le_max_right _ _⟩
@[simp] lemma E_time (t f) : (c.time t).E f = c.E f := rfl
lemma cost_time {t} (h : 0 ≤ t) : (c.time t).cost = t := max_eq_left h
noncomputable def unif (α : Type) [Fintype α] [Nonempty α] : Comp α :=
  ⟨fun _ => 1 / Fintype.card α, 0, fun _ => by positivity, by
    rw [show U α = univ by ext; simp]; simp, le_rfl⟩
lemma E_unif {α : Type} [Fintype α] [Nonempty α] (f) : (unif α).E f = (∑ a, f a) / Fintype.card α := by
  rw [E_eq, sum_div]; exact sum_congr rfl fun _ _ => by simp [unif]; ring
/-- repeat c until P. If Pr P = 0 the value is arbitrary; the lemmas weigh the loop by Pr P. -/
noncomputable def loop (P : α → Prop) : Comp α :=
  if h : c.Pr P = 0 then c else
    ⟨fun a => c.w a * ind (P a) / c.Pr P, c.cost / c.Pr P,
      fun a => div_nonneg (mul_nonneg (c.w0 a) (ind0 _)) (c.Pr0 _), by rw [← sum_div]; exact div_self h,
      div_nonneg c.c0 (c.Pr0 _)⟩
lemma loop_E (P f) : c.Pr P * (c.loop P).E f = c.E fun a => ind (P a) * f a := by
  unfold loop; split_ifs with h
  · rw [h, zero_mul, c.E_ind_zero h]
  · simp only [E, mul_sum]; exact sum_congr rfl fun a _ => by field_simp
/-- Pr P times the expected time of the loop is at most the time of one trial. -/
lemma loop_cost (P) : c.Pr P * (c.loop P).cost ≤ c.cost := by
  unfold loop; split_ifs with h
  · rw [h, zero_mul]; exact c.c0
  · exact (mul_div_cancel₀ _ h).le
/-- at most n+1 trials, the last one returned -/
noncomputable def tries (P : α → Prop) : ℕ → Comp α
  | 0 => c
  | n + 1 => c.bind fun a => if P a then pure a else tries P n
/-- the loop cut after n+1 trials converges to `loop` in law and in mean time (Wald). -/
theorem loop_limit (P) (h : c.Pr P ≠ 0) (f) (n) :
    (c.tries P n).E f - (c.loop P).E f = (1 - c.Pr P) ^ n * (c.E f - (c.loop P).E f) ∧
    (c.loop P).cost - (c.tries P n).cost = (1 - c.Pr P) ^ (n + 1) * (c.loop P).cost := by
  have hc : c.Pr P * (c.loop P).cost = c.cost := by unfold loop; rw [dif_neg h]; exact mul_div_cancel₀ _ h
  induction n with
  | zero => simp only [tries]; constructor; ring; linear_combination hc
  | succ n ih =>
    have e1 : (c.tries P (n+1)).E f = c.E (fun a => ind (P a) * f a) + (1 - c.Pr P) * (c.tries P n).E f := by
      rw [tries, E_bind, Pr, ← c.E_const 1, ← E_sub, ← E_mul', ← E_add]
      exact c.E_congr fun a => by by_cases x : P a <;> simp [x]
    have e2 : (c.tries P (n+1)).cost = c.cost + (1 - c.Pr P) * (c.tries P n).cost := by
      rw [tries, cost_bind, Pr, ← c.E_const 1, ← E_sub, ← E_mul']
      congr 1; exact c.E_congr fun a => by by_cases x : P a <;> simp [x]
    rw [e1, e2, ← loop_E]
    constructor
    · linear_combination (1 - c.Pr P) * ih.1
    · linear_combination (1 - c.Pr P) * ih.2 + hc

variable [Fintype ι]
lemma prod_sum' (f : ι → α → ℝ) : ∑ x ∈ U (ι → α), ∏ i, f i (x i) = ∏ i, ∑ a ∈ U α, f i a := by
  rw [prod_univ_sum]; congr 1; ext; simp
/-- independent runs, one per index -/
noncomputable def pi (c : ι → Comp α) : Comp (ι → α) :=
  ⟨fun x => ∏ i, (c i).w (x i), ∑ i, (c i).cost, fun x => prod_nonneg fun i _ => (c i).w0 _,
    by rw [prod_sum' fun i => (c i).w]; simp [Comp.w1], sum_nonneg fun i _ => (c i).c0⟩
@[simp] lemma cost_pi (c : ι → Comp α) : (pi c).cost = ∑ i, (c i).cost := rfl
lemma pi_prod (c : ι → Comp α) (f : ι → α → ℝ) : ((pi c).E fun x => ∏ i, f i (x i)) = ∏ i, (c i).E (f i) := by
  simp only [E, pi, ← prod_mul_distrib]; exact prod_sum' fun i a => (c i).w a * f i a
lemma pi_one (c : ι → Comp α) (i) (f : α → ℝ) : ((pi c).E fun x => f (x i)) = (c i).E f := by
  have := pi_prod c fun j a => if j = i then f a else 1
  simp only [prod_ite_eq', mem_univ, if_true] at this
  rw [this, prod_eq_single i (fun j _ n => by simp [n]) (by simp)]; simp
/-- a function of the coordinates in S sees only their laws -/
lemma pi_mask (c c' : ι → Comp α) (S : ι → Prop) (h : ∀ i, S i → ∀ f, (c i).E f = (c' i).E f) (f : (ι → α) → ℝ)
    (hf : ∀ x y, (∀ i, S i → x i = y i) → f x = f y) : (pi c).E f = (pi c').E f := by
  obtain ⟨d⟩ := (pi c).nonempty
  have e : ∀ x, f x = ∑ y ∈ U (ι → α), f y * ∏ i, ind ((if S i then x i else d i) = y i) := fun x => by
    rw [sum_eq_single (fun i => if S i then x i else d i) (fun y _ n => ?_) (by simp)]
    · simp only [ind_true, prod_const_one, mul_one]; exact hf _ _ fun i s => by simp [s]
    · obtain ⟨i, n⟩ := Function.ne_iff.1 n
      rw [prod_eq_zero (mem_univ i) (ind_neg n.symm), mul_zero]
  rw [(pi c).E_congr e, (pi c').E_congr e, E_sum, E_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [E_mul, E_mul, pi_prod c fun i a => ind ((if S i then a else d i) = y i),
    pi_prod c' fun i a => ind ((if S i then a else d i) = y i)]
  congr 1
  exact prod_congr rfl fun i _ => by by_cases s : S i; exact h i s _; simp [s]
lemma pi_bind (c : ι → Comp α) (k : ι → α → Comp β) (f) :
    (pi fun i => (c i).bind (k i)).E f = (pi c).E fun x => (pi fun i => k i (x i)).E f := by
  rw [← E_bind]
  exact sum_congr rfl fun y _ => by
    congr 1; exact (pi_prod c fun i a => (k i a).w (y i)).symm
/-- pick i with chance f i, or nothing -/
noncomputable def sub (f : ι → ℝ) : Comp (Option ι) :=
  if h : (∀ i, 0 ≤ f i) ∧ ∑ i, f i ≤ 1 then
    ⟨fun o => o.elim (1 - ∑ i, f i) f, 0, fun o => by cases o; simpa using h.2; exact h.1 _, by
      rw [show U (Option ι) = univ by ext; simp]; simp, le_rfl⟩ else pure none
lemma E_sub' {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∑ i, f i ≤ 1) (g : Option ι → ℝ) (hg : g none = 0) :
    (sub f).E g = ∑ i, f i * g (some i) := by
  unfold sub; rw [dif_pos ⟨h0, h1⟩, E_eq]; simp [hg]
@[simp] lemma cost_sub (f : ι → ℝ) : (sub f).cost = 0 := by unfold sub; split_ifs <;> rfl
lemma E_pos {f : α → ℝ} (h : ∀ a, 0 ≤ f a) {a} (ha : c.w a ≠ 0) (hf : 0 < f a) : 0 < c.E f :=
  lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (c.w0 a) ha.symm) hf)
    (single_le_sum (f := fun a => c.w a * f a) (fun a _ => mul_nonneg (c.w0 a) (h a)) (by simp))
lemma E_cadd (t : ℝ) (f : α → ℝ) : (c.E fun a => t + f a) = t + c.E f := by rw [E_add, E_const]
lemma loop_supp {P a} (h : c.Pr P ≠ 0) (ha : (c.loop P).w a ≠ 0) : P a := by
  unfold loop at ha; rw [dif_neg h] at ha
  by_contra n; simp [n] at ha
lemma pi_supp {c : ι → Comp α} {x} (h : (pi c).w x ≠ 0) (i) : (c i).w (x i) ≠ 0 :=
  prod_ne_zero_iff.1 h i (mem_univ i)
end Comp
end FiniteLaws
