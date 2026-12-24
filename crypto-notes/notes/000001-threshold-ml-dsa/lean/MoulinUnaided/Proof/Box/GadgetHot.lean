import MoulinUnaided.Proof.Box.GadgetNum
import MoulinUnaided.Statement.ProgramsGive
open Moulin
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
open scoped ENNReal
variable {view : ℕ → Fp} {w : ℕ} {A B : Finset (Fin 7)} {p : Finset (Fin 7) → Fp} {b : Fin 7 → Fp}

def joint (A B : Finset (Fin 7)) (p : Finset (Fin 7) → Fp) : Finset (Fin 7) → Fp :=
  fun T => if Joins A B T then p (T ∩ A) * p (T ∩ B) else p T
theorem total_join (F : (Finset (Fin 7) → Fp) → ℕ → ℝ≥0∞) : (join A B p).total view w F = F (joint A B p) w :=
  congrArg (F · w) (funext fun T => by unfold joint; split_ifs <;> rfl)
def Holds (b : Fin 7 → Fp) (p : Finset (Fin 7) → Fp) (T : Finset (Fin 7)) : Prop := p T = ∏ i ∈ T, b i
theorem holds_joint (hd : Disjoint A B) (hA : ∀ T ⊆ A, Holds b p T) (hB : ∀ T ⊆ B, Holds b p T) {T : Finset (Fin 7)}
    (h : Holds b p T ∨ T ⊆ A ∪ B) : Holds b (joint A B p) T := by
  unfold Holds joint
  split_ifs with hj
  · rw [hA _ inter_subset_right, hB _ inter_subset_right,
      ← prod_union (hd.mono inter_subset_right inter_subset_right), ← inter_union_distrib_left, inter_eq_left.2 hj.1]
  · refine h.elim id fun hT => ?_
    by_cases ha : (T ∩ A).Nonempty
    · refine hA T fun i hi => (mem_union.1 (hT hi)).elim id fun hb => absurd ⟨hT, ha, i, mem_inter.2 ⟨hi, hb⟩⟩ hj
    · exact hB T fun i hi => (mem_union.1 (hT hi)).elim (fun h' => absurd ⟨i, mem_inter.2 ⟨hi, h'⟩⟩ ha) id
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
theorem total_hot (gr : Fp) (F : (Fin 120 → Fp) → ℕ → ℝ≥0∞) :
    (Num.of 22 gr.val).hot.total view w F = F (hots gr) w := by
  let x := Num.of 22 gr.val
  let b (i : Fin 7) : Fp := bitAt gr.val (37 + i)
  let p (T : Finset (Fin 7)) : Fp := if T = ∅ then 1 else if T = {1, 2} then x.pair 19 else if T = {3, 4} then x.pair 20
    else if T = {5, 6} then x.pair 21 else ∑ j ∈ T, x.bit (.ofNat 22 ((37 + j) / 2), .ofNat 2 (37 + j))
  have one (T) (h : #T ≤ 1) : Holds b p T := by
    have ne {i j : Fin 7} (hij : i ≠ j) : T ≠ {i, j} := fun e => by rw [e, card_pair hij] at h; omega
    obtain ⟨j, hj⟩ := card_le_one_iff_subset_singleton.1 h
    rcases subset_singleton_iff.1 hj with e | e
    · rw [Holds, e, prod_empty]; exact if_pos rfl
    · refine (if_neg (e ▸ singleton_ne_empty j)).trans ((if_neg (ne (by decide))).trans ((if_neg (ne (by decide))).trans
        ((if_neg (ne (by decide))).trans ?_)))
      rw [e, sum_singleton, prod_singleton]
      refine congrArg (bitAt _) ?_
      have := j.2
      simp only [Fin.val_ofNat]
      omega
  have two {i j : Fin 7} (hij : i ≠ j) (h : p {i, j} = b j * b i) (T) (hT : T ⊆ {i, j}) : Holds b p T := by
    by_cases hc : #T ≤ 1
    · exact one T hc
    · rw [Holds, eq_of_subset_of_card_le hT (by rw [card_pair hij]; omega), prod_pair hij, h, mul_comm]
  have h0 (T) (hT : T ⊆ {0}) : Holds b p T := one T (card_le_card hT)
  have h12 := two (i := 1) (j := 2) (by decide) ((if_neg (by decide)).trans (if_pos rfl))
  have h34 := two (i := 3) (j := 4) (by decide) ((if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos rfl)))
  have h56 := two (i := 5) (j := 6) (by decide)
    ((if_neg (by decide)).trans ((if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos rfl))))
  have s1 {T} := holds_joint (T := T) (by decide) h56 h34
  have s2 {T} := holds_joint (T := T) (by decide) (fun T h => s1 (.inl (h12 T h))) fun T h => s1 (.inl (h0 T h))
  have s3 (T) := holds_joint (A := {3, 4, 5, 6}) (B := {0, 1, 2}) (T := T) (by decide)
    (fun T h => s2 (.inl (s1 (.inr (h.trans (by decide)))))) (fun T h => s2 (.inr (h.trans (by decide))))
    (.inr ((subset_univ T).trans (by decide)))
  simp only [Num.hot, total_bind, total_join, total_pure]
  refine congrArg (F · w) (funext fun j => ?_)
  refine (sum_congr rfl fun T _ => congrArg _ (s3 T)).trans ((signed_sum _ b).trans ?_)
  simp only [mem_filter, mem_univ, true_and]
  exact cell_bits (val_lt gr) j.2
end MoulinUnaided.Box
