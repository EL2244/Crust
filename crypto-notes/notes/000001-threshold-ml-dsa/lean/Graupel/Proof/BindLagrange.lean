import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
noncomputable section
namespace Graupel.Proof.Bind
open Finset Polynomial
variable {K : Type} [CommRing K]

theorem zero_of_roots (S : Finset ℕ) (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit ((i : K) - j)) (p : K[X])
    (hd : p.natDegree < #S) (h0 : ∀ i ∈ S, p.eval (i : K) = 0) : p = 0 := by
  induction S using Finset.induction_on generalizing p with
  | empty => simp at hd
  | insert a S ha ih =>
    have e : (Polynomial.X - C (a : K)) * (p /ₘ (Polynomial.X - C (a : K))) = p :=
      mul_divByMonic_eq_iff_isRoot.2 (h0 a (mem_insert_self ..))
    generalize p /ₘ (Polynomial.X - C (a : K)) = q at e
    subst e
    by_cases hq : q = 0
    · rw [hq, mul_zero]
    have := Nontrivial.of_polynomial_ne hq
    rw [(monic_X_sub_C (a : K)).natDegree_mul' hq, natDegree_X_sub_C, card_insert_of_notMem ha] at hd
    refine absurd (ih (fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) q (by omega) fun i hi => ?_) hq
    have z := h0 i (mem_insert_of_mem hi)
    rw [eval_mul, eval_sub, eval_X, eval_C] at z
    exact (h i (mem_insert_of_mem hi) a (mem_insert_self ..) fun e => ha (e ▸ hi)).mul_right_eq_zero.1 z
def node (K : Type) [CommRing K] (S : Finset ℕ) (j : ℕ) : K[X] :=
  ∏ k ∈ S.erase j, (Polynomial.X - C (k : K)) * C (Ring.inverse ((j : K) - k))
theorem node_degree (S : Finset ℕ) {j : ℕ} (hj : j ∈ S) : (node K S j).natDegree ≤ #S - 1 := by
  refine (natDegree_prod_le ..).trans ?_
  rw [← card_erase_of_mem hj, card_eq_sum_ones]
  exact sum_le_sum fun k _ => (natDegree_mul_C_le ..).trans (natDegree_X_sub_C_le _)
theorem interpolate (S : Finset ℕ) (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit ((i : K) - j)) (p : K[X])
    (hd : p.natDegree < #S) (a : K) : ∑ j ∈ S, (node K S j).eval a * p.eval (j : K) = p.eval a := by
  have ev (b : K) : (∑ j ∈ S, node K S j * C (p.eval (j : K))).eval b = ∑ j ∈ S, (node K S j).eval b * p.eval (j : K) := by
    simp only [eval_finsetSum, eval_mul, eval_C]
  have deg : (∑ j ∈ S, node K S j * C (p.eval (j : K))).natDegree ≤ #S - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_mul_C_le ..).trans (node_degree S hj)
  have z := zero_of_roots S h (∑ j ∈ S, node K S j * C (p.eval (j : K)) - p)
    ((natDegree_sub_le ..).trans_lt (max_lt (by omega) hd)) fun i hi => by
    rw [eval_sub, ev, sum_eq_single_of_mem i hi fun j _ hj => ?_, node, eval_prod, prod_eq_one fun k hk => ?_, one_mul, sub_self]
    · rw [eval_mul, eval_sub, eval_X, eval_C, eval_C]
      exact Ring.mul_inverse_cancel _ (h i hi k (mem_of_mem_erase hk) (ne_of_mem_erase hk).symm)
    · rw [node, eval_prod, prod_eq_zero (mem_erase.2 ⟨hj.symm, hi⟩) (by simp), zero_mul]
  rw [← ev, sub_eq_zero.1 z]

end Graupel.Proof.Bind
