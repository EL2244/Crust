import Graupel.Keygen.Whole.Proof.Plan
import Graupel.Witness.Resharing.Alg
/-! # Key generation: a dealt point splits into a multiple of the dealt value and a point of the value 0 -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Polynomial
open Graupel.Reshare (basis point unit_point unit_points)
open Tamper (away)
namespace Dealing

/-- The polynomial that is 1 at 0 and 0 at the points of C. -/
def vanishing (C : Finset Party) : ZQ[X] := ∏ j ∈ C, (1 - Polynomial.C (Ring.inverse (point j)) * X)
theorem eval_point (C : Finset Party) (i : Party) : (vanishing C).eval (point i) = away C i := by
  simp only [vanishing, eval_prod, eval_sub, eval_mul, eval_one, eval_C, eval_X]; rfl
theorem eval_origin (C : Finset Party) : (vanishing C).eval 0 = 1 := by
  simp only [vanishing, eval_prod, eval_sub, eval_mul, eval_one, eval_C, eval_X, mul_zero, sub_zero, prod_const_one]
theorem degree_le (C : Finset Party) : (vanishing C).natDegree ≤ #C := by
  refine (natDegree_prod_le ..).trans ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun j _ => (natDegree_sub_le ..).trans
    (max_le (natDegree_one.trans_le zero_le_one) ((natDegree_C_mul_le ..).trans natDegree_X_le))
theorem away_mem {C : Finset Party} {i : Party} (h : i ∈ C) : away C i = 0 :=
  prod_eq_zero h (sub_eq_zero.2 (Ring.inverse_mul_cancel _ (unit_point i)).symm)
theorem card_follows {T N : ℕ} {i : Party} (room : T ≤ N) (most : N ≤ 128) (h : i.val < N) : T - 1 ≤ #(follows T N i) := by
  rw [← Nat.card_Ico 1 T]
  refine card_le_card_of_surjOn (fun j : Party => (j.val + N - i) % N) fun k hk => ?_
  obtain ⟨one, lt⟩ := mem_Ico.1 (mem_coe.1 hk)
  have key (j : Party) (l : j.val < N) (e : (j.val + N - i) % N = k) :
      k ∈ (fun j : Party => (j.val + N - i) % N) '' follows T N i := by
    refine ⟨j, mem_coe.2 (mem_filter.2 ⟨mem_univ _, l, ?_, e ▸ lt⟩), e⟩
    rintro rfl
    rw [Nat.add_sub_cancel_left, Nat.mod_self] at e
    omega
  by_cases c : i + k < N
  · exact key ⟨i + k, by omega⟩ c (by
      rw [show (i.val + k) + N - i = k + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
  · exact key ⟨i + k - N, by omega⟩ (by show i + k - N < N; omega) (by
      rw [show (i.val + k - N) + N - i = k by omega, Nat.mod_eq_of_lt (by omega)])
theorem nodes_apart (i j : Option Party) (h : i ≠ j) : IsUnit (i.elim 0 point - j.elim 0 point) := by
  rcases i with _ | i <;> rcases j with _ | j
  · exact (h rfl).elim
  · simpa using unit_point j
  · simpa using unit_point i
  · exact unit_points fun e => h (congrArg some e)
theorem split {M ι : Type} [DecidableEq ι] [AddCommGroup M] [Module ZQ M] {x : ι → ZQ} (h : ∀ i j, i ≠ j → IsUnit (x i - x j))
    (S : Finset ι) (p : ZQ[X]) (low : p.natDegree < #S) (a : ZQ) (c : M) {v w : ι → M} (e : ∀ o, v o = p.eval (x o) • c + w o) :
    ∑ o ∈ S, basis x S a o • v o = p.eval a • c + ∑ o ∈ S, basis x S a o • w o := by
  simp only [e, smul_add, sum_add_distrib, smul_smul, ← sum_smul]
  exact congrArg (· • c + _) (Proof.Offsets.interpolate x S (fun i _ j _ => h i j) p low a)
end Dealing
open Dealing

theorem deals : Deals := by
  rintro T N C i x c y u ⟨room, most, few⟩ h
  refine ⟨?_, away_mem⟩
  have := card_follows room most h
  rw [← eval_point]
  refine split nodes_apart _ _ ((degree_le C).trans_lt (by rw [card_insertNone]; omega)) _ c ?_
  rintro (_ | j)
  · rw [Option.elim_none, Option.elim_none, Option.elim_none, eval_origin, one_smul, add_zero]
  · rw [Option.elim_some, Option.elim_some, Option.elim_some, eval_point]
    split_ifs with m
    · rw [away_mem m, zero_smul, zero_add]
    · exact add_comm ..
end Graupel.Keygen.Whole
