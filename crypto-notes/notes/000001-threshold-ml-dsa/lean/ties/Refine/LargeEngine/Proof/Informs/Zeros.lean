import Refine.LargeEngine.Statement.Frames
import Refine.LargeEngine.Proof.Pointed
/-! # A polynomial with enough zeros -/
noncomputable section
namespace Refine.LargeEngine.Proof.Informs
open Finset Polynomial Refine.SeedEngine
open large_engine.base (Ring)

/-- If the values at the nodes from m on are zero, the values at m further points fix those at the first m nodes. -/
theorem zero_of_weights {R : Type} [CommRing R] [IsDomain R] {N : List R} {m : ℕ} (le : m ≤ N.length) {x y : ℕ → R}
    (nodes : ∀ i < N.length, ∀ k < N.length, i ≠ k → IsUnit (N.getD i 0 - N.getD k 0))
    (off : ∀ r < m, ∀ k < N.length, x r ≠ N.getD k 0) (inj : ∀ r < m, ∀ s < m, x r = x s → r = s)
    (h : ∀ r < m, ∑ i ∈ range m, weightAt N (x r) i * y i = 0) : ∀ i < m, y i = 0 := by
  let c (i : ℕ) : R := ∏ k ∈ (range N.length).erase i, Ring.inverse (N.getD i 0 - N.getD k 0)
  let P : R[X] := ∑ i ∈ range m, C (c i * y i) * ∏ k ∈ (range m).erase i, (X - C (N.getD k 0))
  have eval_P (z : R) : P.eval z = ∑ i ∈ range m, c i * y i * ∏ k ∈ (range m).erase i, (z - N.getD k 0) := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  have split (z : R) {i : ℕ} (hi : i < m) : weightAt N z i =
      (∏ k ∈ Ico m N.length, (z - N.getD k 0)) * (c i * ∏ k ∈ (range m).erase i, (z - N.getD k 0)) := by
    rw [weightAt, prod_mul_distrib, mul_left_comm, mul_comm (c i), ← prod_union (by simp only [disjoint_left, mem_erase, mem_range, mem_Ico]; omega)]
    congr 2
    ext k
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have zero : P = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero (range m) (v := x) (fun r hr s hs => inj r (by simpa using hr) s (by simpa using hs)) ?_ ?_
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_)
      rw [← smul_eq_C_mul]
      refine ((degree_smul_le _ _).trans degree_le_natDegree).trans_lt ?_
      rw [natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem hi]
      exact_mod_cast Nat.sub_lt (card_pos.2 ⟨i, hi⟩) Nat.one_pos
    · intro r hr
      have ne : ∏ k ∈ Ico m N.length, (x r - N.getD k 0) ≠ 0 :=
        prod_ne_zero_iff.2 fun k hk => sub_ne_zero.2 (off r (mem_range.1 hr) k (mem_Ico.1 hk).2)
      refine (mul_eq_zero.1 ?_).resolve_left ne
      rw [eval_P, mul_sum]
      exact (sum_congr rfl fun i hi => by rw [split _ (mem_range.1 hi)]; ring).trans (h r (mem_range.1 hr))
  intro i hi
  have := eval_P (N.getD i 0)
  rw [zero, eval_zero, sum_eq_single_of_mem i (mem_range.2 hi) fun j _ ne =>
    mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.2 ⟨ne.symm, mem_range.2 hi⟩) (sub_self _))] at this
  have a : c i ≠ 0 := prod_ne_zero_iff.2 fun k hk =>
    (nodes i (by omega) k (mem_range.1 (mem_erase.1 hk).2) (mem_erase.1 hk).1.symm).ringInverse.ne_zero
  have b : ∏ k ∈ (range m).erase i, (N.getD i 0 - N.getD k 0) ≠ 0 := prod_ne_zero_iff.2 fun k hk =>
    (nodes i (by omega) k ((mem_range.1 (mem_erase.1 hk).2).trans_le le) (mem_erase.1 hk).1.symm).ne_zero
  exact (mul_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_right b)).resolve_left a

/-! ## The points modulo 2 or q have no zero divisors -/
/-- The rings modulo 2 and q. -/
def Prime (σ : Ring) : Prop := σ = .Bit ∨ σ = .Q
theorem prime_primeOf (ρ : Ring) : Prime (primeOf ρ) := by cases ρ <;> simp [Prime, primeOf]
theorem unit_of_ne {σ : Ring} (h : Prime σ) {y : Pt σ} (ne : y ≠ 0) : IsUnit y := by
  rcases h with rfl | rfl
  · refine not_not.1 fun n => ne ?_
    obtain ⟨z, rfl⟩ := (order_point (by simp) y).2 n
    rw [two_bit, zero_mul]
  · rw [eq_coord_Q y] at ne ⊢
    exact unit_Q fun e => ne (by simpa using cast_congr (ρ := .Q) (b := 0) (e.trans Int.cast_zero.symm))
instance nontrivial_point (ρ : Ring) : Nontrivial (Pt ρ) := ⟨1, 0, fun e => by
  have := coord_one_mod (ρ := ρ) (N := pub ρ) 0
  rw [e, coord_zero_mod] at this
  simp at this⟩
theorem domain {σ : Ring} (h : Prime σ) : IsDomain (Pt σ) :=
  have : NoZeroDivisors (Pt σ) := ⟨fun e => or_iff_not_imp_left.2 fun ne => (unit_of_ne h ne).mul_right_eq_zero.1 e⟩
  NoZeroDivisors.to_isDomain _

end Refine.LargeEngine.Proof.Informs
