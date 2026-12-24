import Rime.Proof.Lemmas.Laws.GHermAlg
import Rime.Proof.Lemmas.Laws.GHermSpec

open Polynomial Finset
open scoped Nat

namespace Mldsa.LawG

def linC (j k i : ℕ) : ℕ := i ! * j.choose i * k.choose i

lemma linC_zero (j k : ℕ) : linC j k 0 = 1 := by simp [linC]

lemma linC_step (j k i : ℕ) (hij : i ≤ j + 1) (hik : i ≤ k) :
    (linC (j + 2) k (i + 1) : ℝ) = linC (j + 1) k (i + 1)
      + linC (j + 1) k i * ((j + 1 + k - 2 * i : ℕ) : ℝ) - (j + 1 : ℝ) * linC j k i := by
  have e1 : ((j + 2).choose (i + 1) : ℝ) = (j + 1).choose i + (j + 1).choose (i + 1) := by
    exact_mod_cast Nat.choose_succ_succ (j + 1) i
  have e2 : (k.choose (i + 1) : ℝ) * (i + 1) = k.choose i * (k - i) := by
    have := Nat.choose_succ_right_eq k i
    have h : ((k - i : ℕ) : ℝ) = k - i := by push_cast [Nat.cast_sub hik]; ring
    rw [← h]; exact_mod_cast this
  have e3 : (j.choose i : ℝ) * (j + 1) = (j + 1).choose i * (j + 1 - i) := by
    have := Nat.choose_mul_succ_eq j i
    have h : ((j + 1 - i : ℕ) : ℝ) = j + 1 - i := by push_cast [Nat.cast_sub hij]; ring
    rw [← h]; exact_mod_cast this
  have e4 : ((j + 1 + k - 2 * i : ℕ) : ℝ) = j + 1 + k - 2 * i := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  simp only [linC, Nat.factorial_succ]
  push_cast
  rw [e4, e1]
  linear_combination (i ! * (j + 1).choose i : ℝ) * e2 + (i ! * k.choose i : ℝ) * e3

lemma linC_of_lt_left {j k i : ℕ} (h : j < i) : linC j k i = 0 := by
  simp [linC, Nat.choose_eq_zero_of_lt h]
lemma linC_of_lt_right {j k i : ℕ} (h : k < i) : linC j k i = 0 := by
  simp [linC, Nat.choose_eq_zero_of_lt h]

lemma lin_range (k : ℕ) (x : ℝ) (j : ℕ) :
    He j x * He k x = ∑ i ∈ range (k + 1), (linC j k i : ℝ) * He (j + k - 2 * i) x := by
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [sum_range_succ', He_zero]
    simp [linC]
  | one =>
    rw [He_one, sum_range_succ']
    cases k with
    | zero => simp [linC, He_zero, He_one]
    | succ n =>
      rw [sum_range_succ']
      have : ∑ i ∈ range n, (linC 1 (n + 1) (i + 1 + 1) : ℝ) * He (1 + (n + 1) - 2 * (i + 1 + 1)) x = 0 :=
        sum_eq_zero fun i _ => by rw [linC_of_lt_left (by omega)]; simp
      rw [this]
      have a : 1 + (n + 1) - 2 * (0 + 1) = n := by omega
      have b : 1 + (n + 1) - 2 * 0 = n + 2 := by omega
      rw [a, b, He_succ_succ]
      simp [linC]
  | more j h0 h1 =>
    have key : ∀ i ∈ range (k + 1),
        x * ((linC (j + 1) k i : ℝ) * He (j + 1 + k - 2 * i) x)
          - (j + 1 : ℝ) * ((linC j k i : ℝ) * He (j + k - 2 * i) x)
        = (linC (j + 1) k i : ℝ) * He (j + 2 + k - 2 * i) x
          + ((linC (j + 2) k (i + 1) : ℝ) - linC (j + 1) k (i + 1)) * He (j + 2 + k - 2 * (i + 1)) x := by
      intro i hi
      have hik : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
      by_cases hij : i ≤ j + 1
      · have a : j + 2 + k - 2 * i = (j + 1 + k - 2 * i) + 1 := by omega
        have b : j + 2 + k - 2 * (i + 1) = j + k - 2 * i := by omega
        have c : j + 1 + k - 2 * i - 1 = j + k - 2 * i := by omega
        rw [a, b, He_succ, c, linC_step j k i hij hik]
        ring
      · rw [linC_of_lt_left (by omega : j + 1 < i), linC_of_lt_left (by omega : j < i),
          linC_of_lt_left (by omega : j + 2 < i + 1), linC_of_lt_left (by omega : j + 1 < i + 1)]
        simp
    have lhs : He (j + 2) x * He k x
        = x * (He (j + 1) x * He k x) - (j + 1 : ℝ) * (He j x * He k x) := by
      rw [He_succ_succ]; ring
    rw [lhs, h0, h1, mul_sum, mul_sum, ← sum_sub_distrib, sum_congr rfl key, sum_add_distrib]
    simp only [sub_mul]
    rw [sum_sub_distrib]
    have t1 := sum_range_succ' (fun i => (linC (j + 1) k i : ℝ) * He (j + 2 + k - 2 * i) x) (k + 1)
    have t1' := sum_range_succ (fun i => (linC (j + 1) k i : ℝ) * He (j + 2 + k - 2 * i) x) (k + 1)
    have t2 := sum_range_succ' (fun i => (linC (j + 2) k i : ℝ) * He (j + 2 + k - 2 * i) x) (k + 1)
    have t2' := sum_range_succ (fun i => (linC (j + 2) k i : ℝ) * He (j + 2 + k - 2 * i) x) (k + 1)
    rw [linC_of_lt_right (Nat.lt_succ_self k)] at t1' t2'
    rw [linC_zero] at t1 t2
    simp only [Nat.cast_zero, zero_mul, add_zero] at t1' t2'
    linarith

theorem herm_lin : HermSpec.Lin := by
  intro j k x
  rw [lin_range]
  symm
  refine sum_subset (fun i hi => by simp at hi ⊢; omega) fun i hi hn => ?_
  have : j < i := by simp at hi hn; omega
  simp [Nat.choose_eq_zero_of_lt this]

end Mldsa.LawG
