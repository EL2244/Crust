import Quantum.Lift.Statement.Ranking
import Common.Tools.ChallengeLaw
attribute [local irreducible] Common.Ball Common.Challenge.ball
/-! # The ranking of the challenges is one to one -/
namespace Quantum.Ranking
open Common Finset

/-- unrank as a vector. -/
def vec : (n k r : ℕ) → Fin n → ℤ
  | 0, _, _ => Fin.elim0
  | n + 1, 0, r => Fin.cons 0 (vec n 0 r)
  | n + 1, k + 1, r =>
    if r < count n (k + 1) then Fin.cons 0 (vec n (k + 1) r)
    else if r < count n (k + 1) + count n k then Fin.cons 1 (vec n k (r - count n (k + 1)))
    else Fin.cons (-1) (vec n k (r - count n (k + 1) - count n k))
theorem same : ∀ n k r, List.ofFn (vec n k r) = unrank n k r
  | 0, _, _ => by simp [unrank]
  | n + 1, 0, r => by simp only [vec, unrank, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, ← same n 0 r]
  | n + 1, k + 1, r => by
    simp only [vec, unrank]
    split_ifs <;> simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, ← same n]
theorem getD_vec (n k r : ℕ) (i : Fin n) : (unrank n k r).getD i 0 = vec n k r i := by
  rw [← same, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
theorem nth_eq (r : ℕ) : nth r = vec 256 49 r := funext fun i => by rw [nth, getD_vec]
/-- A ternary vector with k nonzero coefficients. -/
def In (n k : ℕ) (v : Fin n → ℤ) : Prop := (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧ (∑ i, if v i ≠ 0 then 1 else 0) = k
theorem count_succ (n k : ℕ) : count (n + 1) (k + 1) = count n (k + 1) + count n k + count n k := by
  simp only [count, Nat.choose_succ_succ, pow_succ]; ring
theorem count_zero (n : ℕ) : count n 0 = 1 := by simp [count]
theorem count_zero_succ (k : ℕ) : count 0 (k + 1) = 0 := by simp [count]
theorem in_cons {n k : ℕ} {a : ℤ} {w : Fin n → ℤ} :
    In (n + 1) k (Fin.cons a w) ↔ (a = -1 ∨ a = 0 ∨ a = 1) ∧ (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧
      (if a ≠ 0 then 1 else 0) + (∑ i, if w i ≠ 0 then 1 else 0) = k := by
  simp only [In, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.forall_fin_succ, and_assoc]
theorem in_zero {k : ℕ} {v : Fin 0 → ℤ} : In 0 k v ↔ k = 0 := by
  simp only [In, Finset.univ_eq_empty, Finset.sum_empty, IsEmpty.forall_iff, true_and]; exact eq_comm
theorem unrank_in : ∀ (n k r : ℕ), r < count n k → In n k (vec n k r)
  | 0, k, r, h => by
    cases k with
    | zero => exact in_zero.2 rfl
    | succ k => simp [count_zero_succ] at h
  | n + 1, 0, r, h => by
    rw [count_zero] at h
    have := unrank_in n 0 r (by rw [count_zero]; exact h)
    simp only [vec]
    refine in_cons.2 ⟨by simp, this.1, ?_⟩
    simpa using this.2
  | n + 1, k + 1, r, h => by
    rw [count_succ] at h
    simp only [vec]
    split_ifs with h1 h2
    · have := unrank_in n (k + 1) r h1
      exact in_cons.2 ⟨by simp, this.1, by simpa using this.2⟩
    · have := unrank_in n k (r - count n (k + 1)) (by omega)
      exact in_cons.2 ⟨by simp, this.1, by rw [this.2]; simp; omega⟩
    · have := unrank_in n k (r - count n (k + 1) - count n k) (by omega)
      exact in_cons.2 ⟨by simp, this.1, by rw [this.2]; simp; omega⟩
theorem rank_unrank : ∀ (n k r : ℕ), r < count n k → index n k (vec n k r) = r
  | 0, k, r, h => by
    cases k with
    | zero => rw [count_zero] at h; simp [index]; omega
    | succ k => simp [count_zero_succ] at h
  | n + 1, 0, r, h => by
    simp only [vec, index, Fin.tail_cons]
    exact rank_unrank n 0 r (by rw [count_zero] at h ⊢; exact h)
  | n + 1, k + 1, r, h => by
    rw [count_succ] at h
    simp only [vec]
    split_ifs with h1 h2
    · simp only [index, Fin.cons_zero, Fin.tail_cons, if_true]; exact rank_unrank n (k + 1) r h1
    · simp only [index, Fin.cons_zero, Fin.tail_cons, one_ne_zero, if_false, if_true]
      rw [rank_unrank n k _ (by omega)]; omega
    · simp only [index, Fin.cons_zero, Fin.tail_cons, show (-1 : ℤ) ≠ 0 by norm_num, show (-1 : ℤ) ≠ 1 by norm_num, if_false]
      rw [rank_unrank n k _ (by omega)]; omega
theorem unrank_rank : ∀ (n k : ℕ) (v : Fin n → ℤ), In n k v → index n k v < count n k ∧ vec n k (index n k v) = v
  | 0, k, v, h => by
    obtain rfl := in_zero.1 h
    exact ⟨by simp [index, count_zero], funext fun i => i.elim0⟩
  | n + 1, 0, v, h => by
    rw [← Fin.cons_self_tail v] at h
    obtain ⟨h0, ht, hw⟩ := in_cons.1 h
    have a0 : v 0 = 0 := by by_contra e; rw [if_pos e] at hw; omega
    have := unrank_rank n 0 (Fin.tail v) ⟨ht, by rw [a0, if_neg (by simp)] at hw; omega⟩
    refine ⟨by simp only [index, count_zero] at this ⊢; exact this.1, ?_⟩
    simp only [vec, index]
    rw [this.2, ← a0, Fin.cons_self_tail]
  | n + 1, k + 1, v, h => by
    rw [← Fin.cons_self_tail v] at h
    obtain ⟨h0, ht, hw⟩ := in_cons.1 h
    rw [count_succ]
    rcases h0 with e | e | e
    · have := unrank_rank n k (Fin.tail v) ⟨ht, by first | (rw [e, if_pos (by norm_num)] at hw; omega) | (rw [e, if_neg (by norm_num)] at hw; omega)⟩
      simp only [index, vec, e, show (-1 : ℤ) ≠ 0 by norm_num, show (-1 : ℤ) ≠ 1 by norm_num, if_false]
      refine ⟨by omega, ?_⟩
      rw [if_neg (by omega), if_neg (by omega), show count n (k + 1) + count n k + index n k (Fin.tail v) - count n (k + 1) - count n k =
        index n k (Fin.tail v) by omega, this.2, ← e, Fin.cons_self_tail]
    · have := unrank_rank n (k + 1) (Fin.tail v) ⟨ht, by first | (rw [e, if_pos (by norm_num)] at hw; omega) | (rw [e, if_neg (by norm_num)] at hw; omega)⟩
      simp only [index, vec, e, if_true]
      exact ⟨by omega, by rw [if_pos this.1, this.2, ← e, Fin.cons_self_tail]⟩
    · have := unrank_rank n k (Fin.tail v) ⟨ht, by first | (rw [e, if_pos (by norm_num)] at hw; omega) | (rw [e, if_neg (by norm_num)] at hw; omega)⟩
      simp only [index, vec, e, one_ne_zero, if_false, if_true]
      refine ⟨by omega, ?_⟩
      rw [if_neg (by omega), if_pos (by omega), show count n (k + 1) + index n k (Fin.tail v) - count n (k + 1) = index n k (Fin.tail v) by omega,
        this.2, ← e, Fin.cons_self_tail]
theorem in_iff (c : Fin 256 → ℤ) : In 256 49 c ↔ c ∈ Ball := by
  rw [Challenge.ball_eq, Challenge.mem_ball, In, Challenge.weight, Finset.card_filter]
theorem card_eq : #Ball = count 256 49 := by rw [card_Ball, count]
theorem table (n : ℕ) (hn : n ≤ 256) (k : ℕ) (hk : k ≤ 49) : count n k < 2 ^ 226 := by
  have h : ∀ k ≤ 49, (256).choose k * 2 ^ k < 2 ^ 226 := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.choose_le_choose k hn)) (h k hk)
theorem ranks : Ranks := by
  have back (r) (h : r < #Ball) : index 256 49 (nth r) = r := by rw [nth_eq]; exact rank_unrank 256 49 r (h.trans_eq card_eq)
  have there (c) (hc : c ∈ Ball) : nth (index 256 49 c) = c := by rw [nth_eq]; exact (unrank_rank 256 49 c ((in_iff c).2 hc)).2
  refine ⟨⟨fun r h => ?_, fun r h r' h' e => by rw [← back r h, e, back r' h'], fun c hc => ?_⟩, there, back, card_eq, table⟩
  · rw [nth_eq]; exact (in_iff _).1 (unrank_in 256 49 r ((Set.mem_Iio.1 h).trans_eq card_eq))
  · exact ⟨_, (unrank_rank 256 49 c ((in_iff c).2 hc)).1.trans_eq card_eq.symm, there c hc⟩
end Quantum.Ranking
