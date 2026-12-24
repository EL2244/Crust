import Moulin.Proof.Signer.Whole.GadgetNum
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function
open scoped ENNReal
variable {A B : Finset (Fin 7)} {b : Fin 7 → Fp}

theorem signed_sum (A : Finset (Fin 7)) (b : Fin 7 → Fp) :
    ∑ T with A ⊆ T, (-1 : Fp) ^ #(T \ A) • ∏ i ∈ T, b i = ∏ i, if i ∈ A then b i else 1 - b i := by
  have e (i) : (if i ∈ A then b i else 1 - b i) = (if i ∈ A then 1 else -1) * b i + if i ∈ A then 0 else 1 := by
    split_ifs <;> ring
  simp only [e]
  rw [prod_add, powerset_univ, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  split_ifs with h
  · rw [prod_eq_one (s := univ \ T) fun i hi => if_neg fun hA => (mem_sdiff.1 hi).2 (h hA), mul_one, prod_mul_distrib,
      prod_ite, prod_const_one, one_mul, prod_const, filter_notMem_eq_sdiff, smul_eq_mul]
  · obtain ⟨i, hi, hT⟩ := not_subset.1 h
    refine (mul_eq_zero_of_right _ (prod_eq_zero (mem_sdiff.2 ⟨mem_univ i, hT⟩) ?_)).symm
    exact if_pos hi
theorem cell_bits {n j : ℕ} (hn : n < 4 ^ 22) (hj : j < 120) :
    (∏ i : Fin 7, if j.testBit i then bitAt n (37 + i) else 1 - bitAt n (37 + i)) = if n / 2 ^ 37 = j then 1 else 0 := by
  have e (i : Fin 7) : (if j.testBit i then bitAt n (37 + i) else 1 - bitAt n (37 + i)) =
      if (n / 2 ^ 37).testBit i = j.testBit i then 1 else 0 := by
    rw [Nat.testBit_div_two_pow, add_comm i.val, bitAt]
    cases j.testBit i <;> cases n.testBit (37 + i) <;> simp
  simp only [e]
  split_ifs with h
  · exact prod_eq_one fun i _ => if_pos (by rw [h])
  refine by_contra fun h0 => h (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < 7
  · exact by_contra fun e => h0 (prod_eq_zero (mem_univ (⟨i, hi⟩ : Fin 7)) (if_neg e))
  · have big : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
end Moulin.Proof.Up
