import EscrowLeaves.PluralityForkMass
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Finset Classical ChallengeRewinding
noncomputable section
namespace Fork
variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}

lemma iid_succ (n : ℕ) (A : (Fin (n+1) → Ω) → Prop) :
    Pr (iid w) A = ∑ ω, w ω * Pr (iid w) (fun x : Fin n → Ω => A (Fin.cons ω x)) := by
  unfold Pr
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => Ω).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have : (Fin.consEquiv fun _ : Fin (n+1) => Ω) (ω, x) = Fin.cons ω x := rfl
  rw [this]
  split_ifs <;> simp [iid, Fin.prod_univ_succ]

lemma Pr_le_one (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (A : Ω → Prop) : Pr w A ≤ 1 := by
  rw [← h1]; exact sum_le_sum fun ω _ => by split_ifs <;> simp [hw]

lemma Pr_false {A : Ω → Prop} (h : ∀ ω, ¬ A ω) : Pr w A = 0 := sum_eq_zero fun ω _ => if_neg (h ω)

lemma Pr_compl (h1 : ∑ ω, w ω = 1) (A : Ω → Prop) : Pr w (fun ω => ¬ A ω) = 1 - Pr w A := by
  rw [← h1]; unfold Pr; rw [← sum_sub_distrib]
  exact sum_congr rfl fun ω _ => by by_cases h : A ω <;> simp [h]

lemma sum_ite_w (h1 : ∑ ω, w ω = 1) (A : Ω → Prop) (x y : ℝ) :
    ∑ ω, w ω * (if A ω then x else y) = Pr w A * x + (1 - Pr w A) * y := by
  rw [← Pr_compl h1]; unfold Pr; rw [sum_mul, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun ω _ => by by_cases h : A ω <;> simp [h]

/-- The list: a set of at most K values such that ANY K values leave at least as much useful mass. -/
theorem heaviest {α : Type*} (U : Ω → Prop) (pre : Ω → α) (K : ℕ) :
    ∃ Lst : Finset α, Lst.card ≤ K ∧ ∀ B : Finset α, B.card ≤ K →
      Pr w (fun ω => U ω ∧ pre ω ∉ Lst) ≤ Pr w (fun ω => U ω ∧ pre ω ∉ B) := by
  obtain ⟨m, hm, h⟩ := exists_min_image (((univ.image pre).powerset).filter fun B => B.card ≤ K)
    (fun B => Pr w (fun ω => U ω ∧ pre ω ∉ B)) ⟨∅, by simp⟩
  refine ⟨m, (mem_filter.1 hm).2, fun B hB => ?_⟩
  have := h (B ∩ univ.image pre) (by
    simp only [mem_filter, mem_powerset]
    exact ⟨inter_subset_right, (card_le_card inter_subset_left).trans hB⟩)
  refine this.trans (le_of_eq (Pr_congr fun ω => by simp))

/-- binTail a n j = Pr[Bin(n,a) < j] -/
def binTail (a : ℝ) (n j : ℕ) : ℝ := ∑ i ∈ range j, n.choose i * a ^ i * (1 - a) ^ (n - i)

lemma binTail_succ (a : ℝ) (n j : ℕ) :
    binTail a (n+1) (j+1) = a * binTail a n j + (1 - a) * binTail a n (j+1) := by
  unfold binTail
  induction j with
  | zero => simp [pow_succ, mul_comm]
  | succ j ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (j+1), sum_range_succ _ j, Nat.choose_succ_succ']
    by_cases h : j + 1 ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      have e1 : j + 1 + m + 1 - (j + 1) = m + 1 := by omega
      have e2 : j + 1 + m - j = m + 1 := by omega
      have e3 : j + 1 + m - (j + 1) = m := by omega
      rw [e1, e2, e3]; push_cast; ring
    · have e0 : n.choose (j+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have e1 : n + 1 - (j + 1) = n - j := by omega
      rw [e0, e1]; push_cast; ring

/-- If any K values leave mass ≥ a, n i.i.d. samples hold at most K distinct values with probability
at most Pr[Bin(n,a) ≤ K] (general starting set B). -/
theorem distinct_tail {α : Type*} (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (pre : Ω → α) (K : ℕ) (a : ℝ)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (ha : ∀ B : Finset α, B.card ≤ K → a ≤ Pr w (fun ω => pre ω ∉ B)) (n : ℕ) :
    ∀ (B : Finset α) (j : ℕ), B.card + j = K + 1 →
      Pr (iid w) (fun x : Fin n → Ω => (B ∪ univ.image (fun i => pre (x i))).card ≤ K) ≤ binTail a n j := by
  have zero : ∀ n (B : Finset α), B.card = K + 1 →
      Pr (iid w) (fun x : Fin n → Ω => (B ∪ univ.image (fun i => pre (x i))).card ≤ K) ≤ binTail a n 0 := by
    intro n B hB
    rw [Pr_false fun x h => by have := card_le_card (subset_union_left (s₁ := B) (s₂ := univ.image (fun i => pre (x i)))); omega]
    simp [binTail]
  induction n with
  | zero =>
    intro B j h
    cases j with
    | zero => exact zero 0 B h
    | succ j =>
      refine (Pr_le_one (iid_nonneg hw) (iid_sum h1) _).trans ?_
      unfold binTail; rw [sum_range_succ']; simp
  | succ n ih =>
    intro B j h
    cases j with
    | zero => exact zero _ B h
    | succ j =>
      rw [iid_succ, binTail_succ]
      have e : ∀ ω (x : Fin n → Ω), B ∪ univ.image (fun i => pre ((Fin.cons ω x : Fin (n+1) → Ω) i)) =
          insert (pre ω) B ∪ univ.image (fun i => pre (x i)) := by
        intro ω x; ext y; simp [Fin.exists_fin_succ]; tauto
      simp_rw [e]
      have mono : binTail a n j ≤ binTail a n (j+1) := by
        unfold binTail; rw [sum_range_succ]
        have : 0 ≤ 1 - a := by linarith
        have : 0 ≤ (n.choose j : ℝ) * a ^ j * (1 - a) ^ (n - j) := by positivity
        linarith
      calc _ ≤ ∑ ω, w ω * (if pre ω ∉ B then binTail a n j else binTail a n (j+1)) := by
            refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω)
            split_ifs with hm
            · rw [insert_eq_of_mem hm]; exact ih B _ h
            · exact ih _ _ (by rw [card_insert_of_notMem hm]; omega)
        _ = _ := by convert sum_ite_w h1 (fun ω => pre ω ∉ B) _ _
        _ ≤ _ := by have := ha B (by omega); nlinarith

/-- Chernoff's bound, with the generating function at 2/3. -/
lemma binTail_le (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (n : ℕ) :
    ∀ j, binTail a n j ≤ (3 / 2) ^ j * (2 / 3) * (1 - a / 3) ^ n := by
  have b0 : 0 ≤ 1 - a / 3 := by linarith
  induction n with
  | zero =>
    intro j
    cases j with
    | zero => simp only [binTail, range_zero, sum_empty]; positivity
    | succ j =>
      have : binTail a 0 (j + 1) = 1 := by unfold binTail; rw [sum_range_succ']; simp
      have h : (1 : ℝ) ≤ (3 / 2) ^ j := one_le_pow₀ (by norm_num)
      rw [this, pow_succ]; linarith
  | succ n ih =>
    intro j
    cases j with
    | zero => simp only [binTail, range_zero, sum_empty]; positivity
    | succ j =>
      rw [binTail_succ]
      have h1 := mul_le_mul_of_nonneg_left (ih j) a0
      have h2 := mul_le_mul_of_nonneg_left (ih (j + 1)) (show 0 ≤ 1 - a by linarith)
      refine (add_le_add h1 h2).trans (le_of_eq ?_)
      rw [pow_succ, pow_succ]; ring

/-- With n a ≥ 1.5 K and K ≥ 16, fewer than K of n trials succeed with probability at most 0.15. -/
lemma binTail_small (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (n K : ℕ) (hK : 16 ≤ K) (hn : 3 * K ≤ 2 * n * a) :
    binTail a n K ≤ 3 / 20 := by
  have e1 : (1 - a / 3) ^ n ≤ Real.exp (-(1 / 2)) ^ K := by
    calc _ ≤ Real.exp (-(a / 3)) ^ n :=
          pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-(a / 3)); linarith) n
      _ ≤ _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; apply Real.exp_le_exp.2; nlinarith
  have e2 : Real.exp (-(1 / 2)) ≤ 1000 / 1648 := by
    have h : Real.exp (-(1 / 2)) ^ 2 * Real.exp 1 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have := Real.exp_one_gt_d9
    have p := Real.exp_pos (-(1 / 2))
    by_contra hc
    rw [not_le] at hc
    have : (1000 / 1648 : ℝ) ^ 2 < Real.exp (-(1 / 2)) ^ 2 := by gcongr
    nlinarith
  have e3 : (3 / 2 : ℝ) ^ K * Real.exp (-(1 / 2)) ^ K ≤ (1500 / 1648) ^ 16 := by
    rw [← mul_pow]
    calc _ ≤ (1500 / 1648 : ℝ) ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
  have e4 : (1500 / 1648 : ℝ) ^ 16 ≤ 9 / 40 := by norm_num
  have e5 := mul_le_mul_of_nonneg_left e1 (show (0 : ℝ) ≤ (3 / 2) ^ K by positivity)
  have := binTail_le a a0 a1 n K
  nlinarith

/-- the law conditioned on U -/
def cond (w : Ω → ℝ) (U : Ω → Prop) (ω : Ω) : ℝ := if U ω then w ω / Pr w U else 0

lemma cond_nonneg (hw : ∀ ω, 0 ≤ w ω) (U : Ω → Prop) (ω : Ω) : 0 ≤ cond w U ω := by
  unfold cond; split_ifs; exact div_nonneg (hw ω) (Pr_nonneg hw _); rfl

lemma Pr_cond (U A : Ω → Prop) : Pr (cond w U) A = Pr w (fun ω => U ω ∧ A ω) / Pr w U := by
  conv_rhs => rw [Pr, sum_div]
  exact sum_congr rfl fun ω _ => by by_cases a : A ω <;> by_cases u : U ω <;> simp [cond, a, u]

lemma cond_sum (U : Ω → Prop) (h : Pr w U ≠ 0) : ∑ ω, cond w U ω = 1 := by
  have := Pr_cond (w := w) U (fun _ => True)
  simp only [and_true] at this
  rw [div_self h] at this; simpa [Pr] using this

#print axioms distinct_tail
#print axioms binTail_small
end Fork
