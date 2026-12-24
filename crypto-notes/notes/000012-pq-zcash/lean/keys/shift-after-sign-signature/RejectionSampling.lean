import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Finite laws, total variation, rejection sampling (distance of the accepted sample to the target, the adaptive multiplicative hop). -/
open Finset
namespace ListRejectionSig.ListSignerMasking

variable {X V : Type*} [Fintype X]

/-- half the l1 distance: total variation when p and q both sum to 1 -/
noncomputable def tv (p q : X → ℝ) : ℝ := (1 / 2) * ∑ x, |p x - q x|

structure IsLaw (p : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  sum : ∑ x, p x = 1

theorem test_le_tv (p q φ : X → ℝ) (hφ : ∀ x, |φ x| ≤ 1 / 2) :
    |∑ x, p x * φ x - ∑ x, q x * φ x| ≤ tv p q := by
  rw [← sum_sub_distrib, tv, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sub_mul, abs_mul]
  nlinarith [hφ x, abs_nonneg (p x - q x)]

theorem tv_le_of_tests (p q : X → ℝ) (e : ℝ)
    (h : ∀ φ : X → ℝ, (∀ x, |φ x| ≤ 1 / 2) → |∑ x, p x * φ x - ∑ x, q x * φ x| ≤ e) :
    tv p q ≤ e := by
  have := h (fun x => if q x ≤ p x then 1 / 2 else -(1 / 2)) (fun x => by
    split_ifs <;> simp [abs_of_pos])
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans this)
  rw [← sum_sub_distrib, tv, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_neg (by linarith)]; ring

open Classical in
/-- image law -/
noncomputable def push (g : X → V) (p : X → ℝ) (v : V) : ℝ := ∑ x, if g x = v then p x else 0

theorem sum_push [Fintype V] (g : X → V) (p : X → ℝ) (φ : V → ℝ) :
    ∑ v, push g p v * φ v = ∑ x, p x * φ (g x) := by
  classical
  simp only [push, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [ite_mul]

theorem tv_triangle (p q r : X → ℝ) : tv p r ≤ tv p q + tv q r := by
  simp only [tv, ← mul_add, ← sum_add_distrib]
  gcongr with x
  exact abs_sub_le _ _ _

/-- conditioning: normalising two nonnegative weights costs l1 / mass -/
theorem tv_normalise (a b : X → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : 0 < ∑ x, b x) :
    tv (fun x => a x / ∑ x, a x) (fun x => b x / ∑ x, b x) ≤ (∑ x, |a x - b x|) / ∑ x, b x := by
  set α := ∑ x, a x with hα
  set β := ∑ x, b x with hβ
  have h1 : |β - α| ≤ ∑ x, |a x - b x| := by
    rw [abs_sub_comm, hα, hβ, ← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
  have hα0 : 0 ≤ α := sum_nonneg fun x _ => ha x
  have h2 : ∑ x, |a x / α - a x / β| ≤ |β - α| / β := by
    rcases hα0.eq_or_lt with h | h
    · have : ∀ x, a x = 0 := fun x =>
        (sum_eq_zero_iff_of_nonneg fun x _ => ha x).mp h.symm x (mem_univ _)
      simp [this]; positivity
    · have : ∀ x, |a x / α - a x / β| = a x * (|β - α| / (α * β)) := fun x => by
        have : a x / α - a x / β = a x * ((β - α) / (α * β)) := by field_simp
        rw [this, abs_mul, abs_div, abs_of_nonneg (ha x), abs_of_pos (mul_pos h hb)]
      simp only [this, ← sum_mul, ← hα]
      apply le_of_eq; field_simp
  have h3 : ∑ x, |a x / β - b x / β| = (∑ x, |a x - b x|) / β := by
    rw [sum_div]; refine sum_congr rfl fun x _ => ?_
    rw [← sub_div, abs_div, abs_of_pos hb]
  have h4 : ∑ x, |a x / α - b x / β| ≤ ∑ x, |a x / α - a x / β| + ∑ x, |a x / β - b x / β| := by
    rw [← sum_add_distrib]; exact sum_le_sum fun x _ => abs_sub_le _ _ _
  have h5 : |β - α| / β ≤ (∑ x, |a x - b x|) / β := by gcongr
  unfold tv; linarith

/-! ### rejection sampling: source p, target q, accept w.p. min(1, q/(M p)) -/

theorem mul_acc (a b M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 < M) :
    a * min 1 (b / (M * a)) = min a (b / M) := by
  rcases ha.eq_or_lt with h | h
  · subst h; rw [zero_mul, min_eq_left]; positivity
  · rw [mul_min_of_nonneg _ _ ha, mul_one]; congr 1; field_simp

/-- acceptance probability of one trial -/
noncomputable def pacc (p q : X → ℝ) (M : ℝ) : ℝ := ∑ x, p x * min 1 (q x / (M * p x))
/-- law of the accepted sample -/
noncomputable def accepted (p q : X → ℝ) (M : ℝ) (x : X) : ℝ :=
  p x * min 1 (q x / (M * p x)) / pacc p q M
/-- delta = sum (q - M p)_+ -/
noncomputable def delta (p q : X → ℝ) (M : ℝ) : ℝ := ∑ x, max (q x - M * p x) 0

/-- the unbounded loop (k rejections, then accept x) outputs x with probability accepted x -/
theorem loop_law (a P : ℝ) (h0 : 0 < P) (h1 : P ≤ 1) :
    HasSum (fun k : ℕ => (1 - P) ^ k * a) (a / P) := by
  have := (hasSum_geometric_of_lt_one (r := 1 - P) (by linarith) (by linarith)).mul_right a
  convert this using 1
  simp [div_eq_inv_mul]

variable {p q : X → ℝ} {M : ℝ}

theorem min_eq (a b M : ℝ) (hM : 0 < M) : min a (b / M) = (b - max (b - M * a) 0) / M := by
  rcases le_total b (M * a) with h | h
  · rw [max_eq_right (by linarith), sub_zero, min_eq_right]; rwa [div_le_iff₀' hM]
  · rw [max_eq_left (by linarith), min_eq_left (by rwa [le_div_iff₀' hM])]; field_simp; ring

theorem pacc_eq (hp : ∀ x, 0 ≤ p x) (hq : IsLaw q) (hM : 0 < M) :
    pacc p q M = (1 - delta p q M) / M := by
  simp only [pacc, delta, mul_acc _ _ _ (hp _) (hq.nonneg _) hM, min_eq _ _ _ hM]
  rw [← sum_div, sum_sub_distrib, hq.sum]

theorem delta_nonneg : 0 ≤ delta p q M := sum_nonneg fun _ _ => le_max_right _ _

theorem accepted_eq' (hp : ∀ x, 0 ≤ p x) (hq : IsLaw q) (hM : 0 < M) (x : X) :
    accepted p q M x = (q x - max (q x - M * p x) 0) / (1 - delta p q M) := by
  rw [accepted, pacc_eq hp hq hM, mul_acc _ _ _ (hp _) (hq.nonneg _) hM, min_eq _ _ _ hM,
    div_div_div_cancel_right₀ hM.ne']

/-- accepted density ≤ ideal / (1 - delta), pointwise -/
theorem accepted_le (hp : ∀ x, 0 ≤ p x) (hq : IsLaw q) (hM : 0 < M) (hd : delta p q M < 1) (x : X) :
    accepted p q M x ≤ q x / (1 - delta p q M) := by
  rw [accepted_eq' hp hq hM]
  have : 0 < 1 - delta p q M := by linarith
  gcongr; linarith [le_max_right (q x - M * p x) 0]

theorem accepted_isLaw (hp : ∀ x, 0 ≤ p x) (hq : IsLaw q) (hM : 0 < M) (hd : delta p q M < 1) :
    IsLaw (accepted p q M) := by
  have h : 0 < pacc p q M := by rw [pacc_eq hp hq hM]; apply div_pos <;> linarith
  constructor
  · intro x; unfold accepted
    have := hp x; have := hq.nonneg x; positivity
  · unfold accepted; rw [← sum_div]; exact div_self h.ne'

/-- TV(accepted, target) ≤ delta -/
theorem tv_accepted (hp : ∀ x, 0 ≤ p x) (hq : IsLaw q) (hM : 0 < M) :
    tv (accepted p q M) q ≤ delta p q M := by
  have hn : ∀ x, 0 ≤ q x - max (q x - M * p x) 0 := fun x => by
    have := mul_nonneg hM.le (hp x)
    have : max (q x - M * p x) 0 ≤ q x := max_le (by linarith) (hq.nonneg x)
    linarith
  have := tv_normalise (fun x => q x - max (q x - M * p x) 0) q hn (by rw [hq.sum]; norm_num)
  simp only [hq.sum, div_one, sum_sub_distrib] at this
  have e : accepted p q M = _ := funext (accepted_eq' hp hq hM)
  rw [e]
  refine this.trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (le_max_right _ _)]

/-! ### adaptive multiplicative hop (the factor (1-delta)^(-q_s)) -/
/-- win probability after n steps of the kernel K from state s -/
noncomputable def value (K : X → X → ℝ) (win : X → ℝ) : ℕ → X → ℝ
  | 0, s => win s
  | n + 1, s => ∑ s', K s s' * value K win n s'

theorem value_le (K K' : X → X → ℝ) (win : X → ℝ) (l : ℝ) (hK : ∀ s s', 0 ≤ K s s')
    (hKK : ∀ s s', K s s' ≤ l * K' s s') (hw : ∀ s, 0 ≤ win s) (n : ℕ) (s : X) :
    0 ≤ value K win n s ∧ value K win n s ≤ l ^ n * value K' win n s := by
  induction n generalizing s with
  | zero => simp [value, hw]
  | succ n ih =>
    refine ⟨sum_nonneg fun s' _ => mul_nonneg (hK _ _) (ih _).1, ?_⟩
    simp only [value, mul_sum]
    refine sum_le_sum fun s' _ => ?_
    calc K s s' * value K win n s' ≤ (l * K' s s') * (l ^ n * value K' win n s') :=
          mul_le_mul (hKK _ _) (ih _).2 (ih _).1 ((hK _ _).trans (hKK _ _))
      _ = _ := by ring

end ListRejectionSig.ListSignerMasking

#print axioms ListRejectionSig.ListSignerMasking.tv_normalise
#print axioms ListRejectionSig.ListSignerMasking.loop_law
#print axioms ListRejectionSig.ListSignerMasking.pacc_eq
#print axioms ListRejectionSig.ListSignerMasking.accepted_le
#print axioms ListRejectionSig.ListSignerMasking.accepted_isLaw
#print axioms ListRejectionSig.ListSignerMasking.tv_accepted
#print axioms ListRejectionSig.ListSignerMasking.value_le
