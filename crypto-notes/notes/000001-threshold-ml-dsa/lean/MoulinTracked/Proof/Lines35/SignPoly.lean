import Mathlib

open Finset Polynomial

namespace MoulinTracked.Proof.Lines35.Sign

noncomputable def pr (P : ℕ[X]) (g : ℕ → ℝ) : ℝ := P.sum fun t a => (a : ℝ) * g t

lemma pr_add (P Q : ℕ[X]) (g : ℕ → ℝ) : pr (P + Q) g = pr P g + pr Q g :=
  sum_add_index _ _ _ (by simp) fun t a b => by push_cast; ring

lemma pr_zero (g : ℕ → ℝ) : pr 0 g = 0 := sum_zero_index _

lemma pr_monomial (n a : ℕ) (g : ℕ → ℝ) : pr (monomial n a) g = a * g n := sum_monomial_index _ _ (by simp)

lemma pr_C (a : ℕ) (g : ℕ → ℝ) : pr (C a) g = a * g 0 := pr_monomial 0 a g

lemma pr_one (g : ℕ → ℝ) : pr 1 g = g 0 := by rw [← C_1, pr_C]; simp

lemma pr_sum {κ : Type} (s : Finset κ) (P : κ → ℕ[X]) (g : ℕ → ℝ) : pr (∑ k ∈ s, P k) g = ∑ k ∈ s, pr (P k) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pr_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, pr_add, ih]

lemma pr_nonneg (P : ℕ[X]) {g : ℕ → ℝ} (e : ∀ t, 0 ≤ g t) : 0 ≤ pr P g :=
  sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (e t)

lemma pr_mul (P Q : ℕ[X]) (g : ℕ → ℝ) : pr (P * Q) g = pr P fun u => pr Q fun v => g (v + u) := by
  induction P using Polynomial.induction_on' with
  | add P P' h h' => rw [add_mul, pr_add, pr_add, h, h']
  | monomial n a =>
    rw [pr_monomial]
    induction Q using Polynomial.induction_on' with
    | add Q Q' h h' => rw [mul_add, pr_add, pr_add, h, h', mul_add]
    | monomial k b => rw [monomial_mul_monomial, pr_monomial, pr_monomial, add_comm]; push_cast; ring

lemma pr_X_mul (Q : ℕ[X]) (g : ℕ → ℝ) : pr (X * Q) g = pr Q fun v => g (v + 1) := by
  rw [pr_mul, ← monomial_one_one_eq_X, pr_monomial]; simp

lemma pr_C_mul (a : ℕ) (Q : ℕ[X]) (g : ℕ → ℝ) : pr (C a * Q) g = a * pr Q g := by rw [pr_mul, pr_C]; rfl

lemma coeff_le_pr (P : ℕ[X]) {g : ℕ → ℝ} (e : ∀ t, 0 ≤ g t) (t : ℕ) : (P.coeff t : ℝ) * g t ≤ pr P g := by
  by_cases h : t ∈ P.support
  · exact single_le_sum (f := fun t => (P.coeff t : ℝ) * g t) (fun t _ => mul_nonneg (Nat.cast_nonneg _) (e t)) h
  · rw [notMem_support_iff.1 h]; simpa using pr_nonneg P e

lemma pr_delta (P : ℕ[X]) (t : ℕ) : pr P (fun u => if u = t then 1 else 0) = P.coeff t := by
  induction P using Polynomial.induction_on' with
  | add P P' h h' => rw [pr_add, h, h', coeff_add]; push_cast; rfl
  | monomial n a => rw [pr_monomial, coeff_monomial]; split_ifs <;> simp

lemma sum_le_pr (P : ℕ[X]) {g : ℕ → ℝ} (e : ∀ t, 0 ≤ g t) (s : Finset ℕ) : ∑ t ∈ s, (P.coeff t : ℝ) * g t ≤ pr P g := by
  rw [← sum_filter_add_sum_filter_not s (· ∈ P.support), sum_eq_zero (s := s.filter fun t => ¬ t ∈ P.support)
    fun t ht => by rw [notMem_support_iff.1 (mem_filter.1 ht).2]; simp, add_zero]
  exact sum_le_sum_of_subset_of_nonneg (fun t ht => (mem_filter.1 ht).2) fun t _ _ => mul_nonneg (Nat.cast_nonneg _) (e t)

lemma eval_split (P : ℕ[X]) (x : ℕ) : P.eval x = P.coeff 0 + x * P.divX.eval x := by
  conv_lhs => rw [← X_mul_divX_add P]
  simp [add_comm]

lemma eval_div {β : ℕ} : ∀ (lo : ℕ) (P : ℕ[X]), P.eval 1 < β → P.eval β / β ^ lo = (divX^[lo] P).eval β ∧
    (divX^[lo] P).eval 1 < β
  | 0, P, h => by simpa using h
  | lo + 1, P, h => by
    have e1 := eval_split P 1
    have h0 : P.coeff 0 < β := by omega
    have hb : 0 < β := by omega
    rw [Function.iterate_succ_apply, pow_succ', ← Nat.div_div_eq_div_mul, eval_split P β,
      Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h0, zero_add]
    exact eval_div lo P.divX (by omega)

lemma coeff_iter (j : ℕ) : ∀ (lo : ℕ) (P : ℕ[X]), (divX^[lo] P).coeff j = P.coeff (j + lo)
  | 0, _ => rfl
  | lo + 1, P => by rw [Function.iterate_succ_apply, coeff_iter j lo, coeff_divX, add_assoc]

lemma eval_mod {β : ℕ} : ∀ (n : ℕ) (P : ℕ[X]), P.eval 1 < β → P.eval β % β ^ n = ∑ j ∈ range n, P.coeff j * β ^ j
  | 0, _, _ => by simp [Nat.mod_one]
  | n + 1, P, h => by
    have e1 := eval_split P 1
    have h0 : P.coeff 0 < β := by omega
    have hb : 0 < β := by omega
    rw [pow_succ', Nat.mod_mul, eval_split P β, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0,
      Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h0, zero_add, eval_mod n P.divX (by omega), sum_range_succ', mul_sum,
      add_comm]
    simp only [coeff_divX, pow_succ, pow_zero, mul_one]
    exact congrArg (· + _) (sum_congr rfl fun j _ => by ring)

noncomputable def win (lo n : ℕ) (P : ℕ[X]) : ℕ[X] := ∑ j ∈ range n, monomial j (P.coeff (j + lo))

theorem eval_win {β : ℕ} (lo n : ℕ) {P : ℕ[X]} (h : P.eval 1 < β) : (win lo n P).eval β = P.eval β / β ^ lo % β ^ n := by
  obtain ⟨h1, h2⟩ := eval_div lo P h
  rw [h1, eval_mod n _ h2]
  simp [win, eval_finsetSum, coeff_iter]

theorem coeff_eq {β : ℕ} (t : ℕ) {P : ℕ[X]} (h : P.eval 1 < β) : P.coeff t = P.eval β / β ^ t % β := by
  have := eval_win t 1 h
  simpa [win] using this

end MoulinTracked.Proof.Lines35.Sign
