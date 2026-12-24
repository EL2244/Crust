import LowerBounds.Reject.Masked.Counts.Proof.Best
/-! # Eigenvectors of invariant matrices and the even split, for any size -/
namespace LowerBounds.Reject.Masked.Rows.Gram
open Finset
open LowerBounds.Reject.Masked.Counts LowerBounds.Reject.Masked.Counts.BestPart

variable {N K : ℕ}

theorem sizes (J P : Finset (Fin N)) : #(J \ P) = #J - #(J ∩ P) ∧ #(P \ J) = #P - #(J ∩ P) ∧
    #(Jᶜ \ P) + (#J + #P) = N + #(J ∩ P) ∧ #(J ∩ P) ≤ #P := by
  have h1 := card_sdiff_add_card_inter J P
  have h2 := card_sdiff_add_card_inter P J
  have h3 := (card_cells J P univ).2.2
  simp only [univ_inter, card_univ, Fintype.card_fin] at h3
  rw [inter_comm] at h2
  omega

/-- The sum of `f` of the overlap with a fixed set of size `p`, over the sets of size `K` that have overlap `k` with a set whose
own overlap with the fixed set is `i`. -/
def around (N K p : ℕ) (f : ℕ → ℤ) (i k : ℕ) : ℤ :=
  ∑ x ∈ range (i + 1), (ch i x : ℤ) * if x ≤ k then (ch (K - i) (k - x) : ℤ) *
    ∑ z ∈ range (p - i + 1), (ch (p - i) z : ℤ) *
      (if k + z ≤ K then (ch (N + i - (K + p)) (K - (k + z)) : ℤ) * f (x + z) else 0) else 0

theorem around_sum (P : Finset (Fin N)) (J : Sets N K) (f : ℕ → ℤ) (k : ℕ) :
    ∑ B : Sets N K, (if #(B.1 ∩ J.1) = k then (f #(B.1 ∩ P) : ℝ) else 0) = around N K #P f #(J.1 ∩ P) k := by
  obtain ⟨s1, s2, s3, -⟩ := sizes J.1 P
  rw [J.2] at s1 s3
  have s4 : #(J.1ᶜ \ P) = N + #(J.1 ∩ P) - (K + #P) := by omega
  rw [sum_sets (k := K) fun B => if #(B ∩ J.1) = k then (f #(B ∩ P) : ℝ) else 0]
  have key := sum_four J.1 P fun x y z w => if x + y = k then if k + z + w = K then (f (x + z) : ℝ) else 0 else 0
  rw [s1, s2, s4] at key
  refine Eq.trans (sum_congr rfl fun B _ => ?_) (key.trans ?_)
  · obtain ⟨c1, c2, c3⟩ := card_cells J.1 P B
    rw [c3, c1, c2]
    by_cases h : #(B ∩ (J.1 ∩ P)) + #(B ∩ (J.1 \ P)) = k
    · simp only [h, if_true]
    · simp only [h, if_false, ite_self]
  · unfold around
    push_cast [ch_eq]
    refine sum_congr rfl fun x _ => congrArg _ ?_
    rw [← sum_pick (K - #(J.1 ∩ P)) x k fun _ => ∑ z ∈ range (#P - #(J.1 ∩ P) + 1), ((#P - #(J.1 ∩ P)).choose z : ℝ) *
      if k + z ≤ K then ((N + #(J.1 ∩ P) - (K + #P)).choose (K - (k + z)) : ℝ) * f (x + z) else 0]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    split_ifs
    · exact sum_congr rfl fun z _ => congrArg _ (sum_pick _ _ _ fun _ => (f (x + z) : ℝ))
    · simp

/-- A function of the overlap with a fixed set that passes the check is an eigenvector of each matrix that reads only the
overlap. -/
theorem eigen_sum (P : Finset (Fin N)) (J : Sets N K) {z e : ℕ → ℤ}
    (h : ∀ i < #P + 1, K + #P ≤ N + i → ∀ k < K + 1, around N K #P z i k = e k * z i) (f : ℕ → ℝ) :
    ∑ B : Sets N K, f #(B.1 ∩ J.1) * z #(B.1 ∩ P) = (∑ k ∈ range (K + 1), e k * f k) * z #(J.1 ∩ P) := by
  obtain ⟨-, -, s3, s4⟩ := sizes J.1 P
  have hJ : #J.1 = K := J.2
  have e' : ∀ B : Sets N K, f #(B.1 ∩ J.1) * z #(B.1 ∩ P) =
      ∑ k ∈ range (K + 1), f k * if #(B.1 ∩ J.1) = k then (z #(B.1 ∩ P) : ℝ) else 0 := fun B => by
    have : #(B.1 ∩ J.1) ≤ K := (card_le_card inter_subset_right).trans_eq hJ
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_range, if_pos (Nat.lt_succ_of_le this)]
  simp_rw [e']
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_sum, around_sum P, h _ (by omega) (by omega) k (mem_range.1 hk)]
  push_cast; ring

/-- The entry of the matrix of the even split at two sets with overlap `k`. -/
def entry (N T k : ℕ) : ℚ :=
  ∑ x ∈ range (k + 1), (ch k x : ℚ) * ∑ y ∈ range (T - 1 - k + 1), (ch (T - 1 - k) y : ℚ) *
    ∑ z ∈ range (T - 1 - k + 1), (ch (T - 1 - k) z : ℚ) * if x + y + z ≤ T then
      (ch (N + k - (T - 1 + (T - 1))) (T - (x + y + z)) : ℚ) *
        ((T - (x + y + z) : ℕ) * (1 / (T - (x + y) : ℕ) * (1 / (T - (x + z) : ℕ)))) else 0

/-- The matrix of the even split reads only the overlap. -/
theorem even_sum {T : ℕ} (J J' : Sets N (T - 1)) :
    ∑ S : Sets N T, ∑ i ∈ S.1, even S i J * even S i J' = entry N T #(J.1 ∩ J'.1) := by
  obtain ⟨s1, s2, s3, -⟩ := sizes J.1 J'.1
  rw [J.2] at s1 s3; rw [J'.2] at s2 s3
  have s4 : #(J.1ᶜ \ J'.1) = N + #(J.1 ∩ J'.1) - (T - 1 + (T - 1)) := by omega
  have e : ∀ S : Sets N T, ∑ i ∈ S.1, even S i J * even S i J' =
      #(S.1 ∩ (J.1ᶜ \ J'.1)) * (1 / #(S.1 \ J.1) * (1 / #(S.1 \ J'.1)) : ℝ) := fun S => by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_ite_mem]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ J.1 <;> by_cases h' : i ∈ J'.1 <;> simp [even, h, h']
  simp_rw [e]
  rw [sum_sets (k := T) fun S => #(S ∩ (J.1ᶜ \ J'.1)) * (1 / #(S \ J.1) * (1 / #(S \ J'.1)) : ℝ)]
  have key := sum_four J.1 J'.1 fun x y z w =>
    if x + y + z + w = T then (w : ℝ) * (1 / (T - (x + y) : ℕ) * (1 / (T - (x + z) : ℕ))) else 0
  rw [s1, s2, s4] at key
  refine Eq.trans (sum_congr rfl fun B _ => ?_) (key.trans ?_)
  · obtain ⟨c1, c2, c3⟩ := card_cells J.1 J'.1 B
    rw [← c3, ← c1, ← c2]
    split_ifs with h
    · have t1 := card_sdiff_add_card_inter B J.1
      have t2 := card_sdiff_add_card_inter B J'.1
      rw [show #(B \ J.1) = T - #(B ∩ J.1) by omega, show #(B \ J'.1) = T - #(B ∩ J'.1) by omega]
    · rfl
  · unfold entry
    simp only [ch_eq, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero,
      Rat.cast_div, Rat.cast_one]
    exact sum_congr rfl fun x _ => congrArg _ (sum_congr rfl fun y _ => congrArg _ (sum_congr rfl fun z _ =>
      congrArg _ (sum_pick _ _ _ fun w => (w : ℝ) * (1 / (T - (x + y) : ℕ) * (1 / (T - (x + z) : ℕ))))))

end LowerBounds.Reject.Masked.Rows.Gram
