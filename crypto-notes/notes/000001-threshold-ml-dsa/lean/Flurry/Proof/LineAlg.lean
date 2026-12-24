import Flurry.Statement.Sharing
import Common.Basic
/-! # Algebra of sharing: party numbers, Lagrange weights and the free places -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function Polynomial
variable {n : ℕ}

theorem node_none : node (none : Option (Fin n)) = 0 := rfl
theorem node_some (j : Fin n) : node (some j) = ((j.val + 1 : ℕ) : Fq) := rfl

/-- Party numbers are distinct and not 0 while n < q. -/
theorem node_injective (hn : n < q) : Injective (node (n := n)) := by
  intro a b h
  have key : ∀ j : Fin n, ((j.val + 1 : ℕ) : Fq).val = j.val + 1 := fun j => ZMod.val_cast_of_lt (by omega)
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · exfalso; have := congrArg ZMod.val h; simp only [node_none, node_some, ZMod.val_zero, key] at this; omega
  · exfalso; have := congrArg ZMod.val h; simp only [node_none, node_some, ZMod.val_zero, key] at this; omega
  · have := congrArg ZMod.val h; simp only [node_some, key] at this
    exact congrArg some (Fin.ext (by omega))

theorem node_injOn (hn : n < q) (P : Finset (Option (Fin n))) : Set.InjOn node (P : Set (Option (Fin n))) :=
  (node_injective hn).injOn

/-- basis is the value of Mathlib's Lagrange basis polynomial. -/
theorem basis_eq (P : Finset (Option (Fin n))) (a : Option (Fin n)) (x : Fq) :
    basis P a x = (Lagrange.basis P node a).eval x := by
  unfold basis Lagrange.basis
  rw [eval_prod]
  refine prod_congr rfl fun b _ => ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, div_eq_mul_inv]; ring

/-- A polynomial of degree below |P| is the sum of its values at the points of P, weighted by basis. -/
theorem interp_eval (hn : n < q) (P : Finset (Option (Fin n))) (f : Fq[X]) (hf : f.degree < #P) (x : Fq) :
    ∑ a ∈ P, basis P a x * f.eval (node a) = f.eval x := by
  conv_rhs => rw [Lagrange.eq_interpolate (node_injOn hn P) hf]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_mul, eval_C, basis_eq, mul_comm]

/-- The polynomial L of degree |C| with L(0) = 1 and L = 0 on C. -/
def linePoly (C : Finset (Fin n)) : Fq[X] := Lagrange.basis (insertNone C) node none

theorem line_eq (C : Finset (Fin n)) (j : Fin n) : line C j = (linePoly C).eval (node (some j)) := basis_eq _ _ _

theorem linePoly_degree (hn : n < q) (C : Finset (Fin n)) : (linePoly C).degree = #C := by
  unfold linePoly
  rw [Lagrange.degree_basis (node_injOn hn _) (mem_insertNone.2 (by simp)), card_insertNone]; simp

theorem linePoly_zero (hn : n < q) (C : Finset (Fin n)) : (linePoly C).eval 0 = 1 := by
  have := Lagrange.eval_basis_self (v := node) (node_injOn hn (insertNone C)) (i := none) (by simp)
  simpa [linePoly, node_none] using this

theorem line_corrupt (C : Finset (Fin n)) {j : Fin n} (hj : j ∈ C) : line C j = 0 := by
  rw [line_eq, linePoly]
  exact Lagrange.eval_basis_of_ne (by simp) (by simpa using hj)

/-- The weight lambda_i is the value at 0 of the Lagrange basis on S. -/
theorem weight_eq (S : Finset (Fin n)) (i : Fin n) :
    weight S i = (Lagrange.basis S (fun j => node (some j)) i).eval 0 := by
  unfold weight Lagrange.basis
  rw [eval_prod]
  refine prod_congr rfl fun j _ => ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, zero_sub, div_eq_mul_inv]
  rw [show node (some i) - node (some j) = -(node (some j) - node (some i)) by ring, inv_neg]; ring

/-- A polynomial of degree below |S| at 0 is the weighted sum of its values at the parties of S. -/
theorem weight_sum (hn : n < q) (S : Finset (Fin n)) (f : Fq[X]) (hf : f.degree < #S) :
    ∑ i ∈ S, weight S i * f.eval (node (some i)) = f.eval 0 := by
  have inj : Set.InjOn (fun j : Fin n => node (some j)) (S : Set (Fin n)) :=
    fun a _ b _ h => Option.some_injective _ (node_injective hn h)
  conv_rhs => rw [Lagrange.eq_interpolate inj hf]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_mul, eval_C, weight_eq, mul_comm]

theorem free_val (i j : Fin n) : (j.val + n - i.val) % n = ((j - i : Fin n) : ℕ) := by
  rw [Fin.val_sub]; congr 1; omega

theorem card_free (t : ℕ) (i : Fin n) (ht : t ≤ n + 1) : #(free t i) = t - 1 := by
  have : NeZero n := ⟨by have := i.pos; omega⟩
  have : free t i = (univ.filter fun d : Fin n => d.val < t - 1).map (Equiv.addRight i).toEmbedding := by
    ext j; simp only [free, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight]
    constructor
    · intro h; exact ⟨j - i, by rw [← free_val]; exact h, by simp⟩
    · rintro ⟨d, hd, rfl⟩; rw [free_val]; simpa using hd
  rw [this, card_map, Fin.card_filter_val_lt]; omega
end Flurry
