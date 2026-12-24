import Mathlib
/-! # The weights of Lagrange's formula on points in a row -/
namespace Refine.GlazeLasting.Code
open Finset Polynomial

/-- n choose k, in a form that the kernel computes fast. -/
def ch (n k : ℕ) : ℕ := n.descFactorial k / k.factorial
theorem ch_eq (n k : ℕ) : ch n k = n.choose k := (Nat.choose_eq_descFactorial_div_factorial n k).symm
/-- The size of the weight of point j among the points 1 to m at a point x above them. -/
def wt (m j x : ℕ) : ℕ := ch (x - 1) (j - 1) * ch (x - j - 1) (m - j)
def sg (m j : ℕ) : ℤ := if (m - 1 - j) % 2 = 0 then 1 else -1
def num (m j : ℕ) (y : ℤ) : ℤ := (((List.range m).filter (· ≠ j)).map fun i => y - (i : ℕ)).prod
theorem num_eq (m j : ℕ) (y : ℤ) : num m j y = ∏ i ∈ (range m).erase j, (y - (i : ℕ)) := by
  rw [num, ← filter_ne', prod_filter]
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.filter_append, List.map_append, List.prod_append, ih, prod_range_succ]; by_cases h : m = j <;> simp [h]

variable {K : Type} [Field K]
theorem eval_through (far : ∀ a b : ℕ, a < 64 → b < 64 → (a : K) = b → a = b) (first m : ℕ) (hm : first + m ≤ 64) (v : ℕ → K) (x : ℕ)
    (w : ℕ → ℤ) (hw : ∀ j < m, num m j ((x : ℤ) - first) = w j * num m j j) :
    (Lagrange.interpolate (range m) (fun j => ((first + j : ℕ) : K)) v).eval (x : K) = ∑ j ∈ range m, v j * (w j : K) := by
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [eval_mul, eval_C, Lagrange.basis, eval_prod]
  congr 1
  have e := congrArg (Int.cast : ℤ → K) (hw j hj)
  rw [num_eq, num_eq] at e
  push_cast at e
  have nz : ∏ i ∈ (range m).erase j, ((j : K) - i) ≠ 0 := prod_ne_zero_iff.2 fun i hi h => by
    have := mem_erase.1 hi
    exact this.1 (far j i (by omega) (by have := mem_range.1 this.2; omega) (sub_eq_zero.1 h)).symm
  rw [← mul_div_cancel_right₀ (w j : K) nz, ← e, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  push_cast
  rw [show (first : K) + j - (first + i) = j - i by ring, div_eq_inv_mul]; ring

theorem row_weights : ∀ c < 31, ∀ j < 12, num 12 j (((13 + c : ℕ) : ℤ) - (1 : ℕ)) = sg 12 j * wt 12 (j + 1) (13 + c) * num 12 j j := by decide +kernel
theorem opened_weights : ∀ c < 8, ∀ j < 23, num 23 j (((13 + (23 + c) : ℕ) : ℤ) - (13 : ℕ)) = sg 23 j * wt 23 (j + 1) (24 + c) * num 23 j j := by decide +kernel
theorem point_weights : ∀ p < 12, ∀ j < 23, num 23 j (((1 + p : ℕ) : ℤ) - (13 : ℕ)) = sg 23 j * wt 23 (23 - j) (24 + (11 - p)) * num 23 j j := by decide +kernel
theorem row_small : ∀ c < 31, ∀ j < 12, wt 12 (j + 1) (13 + c) < 2 ^ 50 := by decide +kernel
theorem opened_small : ∀ c < 8, ∀ j < 23, wt 23 (j + 1) (24 + c) < 2 ^ 50 := by decide +kernel
/-- The sum of the first n of twelve weights. -/
def tot (j n : ℕ) : ℕ := ((List.range n).map fun p => wt 23 (23 - j) (24 + p)).sum
theorem tot_small : ∀ j < 23, ∀ n ≤ 12, tot j n < 2 ^ 50 := by decide +kernel
theorem tot_last : tot 22 12 ≠ 0 := by decide +kernel
end Refine.GlazeLasting.Code
