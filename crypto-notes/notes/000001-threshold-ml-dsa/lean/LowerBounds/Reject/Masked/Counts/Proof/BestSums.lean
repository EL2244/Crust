import LowerBounds.Reject.Masked.Counts.Proof.BestCount
import LowerBounds.Reject.Masked.Counts.Proof.BestTables
/-! # Eigenvectors of invariant matrices, and the matrix of the even split -/
namespace LowerBounds.Reject.Masked.Counts.BestPart
open Finset

theorem sizes (J P : Finset (Fin 25)) : #(J \ P) = #J - #(J ∩ P) ∧ #(P \ J) = #P - #(J ∩ P) ∧
    #(Jᶜ \ P) + (#J + #P) = 25 + #(J ∩ P) ∧ #(J ∩ P) ≤ #P := by
  have h1 := card_sdiff_add_card_inter J P
  have h2 := card_sdiff_add_card_inter P J
  have h3 := (card_cells J P univ).2.2
  simp only [univ_inter, card_univ, Fintype.card_fin] at h3
  rw [inter_comm] at h2
  omega

theorem around_sum {P : Finset (Fin 25)} (hP : #P = 12) (J : Sets 25 (17 - 1)) (m k : ℕ) :
    ∑ B : Sets 25 (17 - 1), (if #(B.1 ∩ J.1) = k then (zonal m #(B.1 ∩ P) : ℝ) else 0) = around m #(J.1 ∩ P) k := by
  obtain ⟨s1, s2, s3, -⟩ := sizes J.1 P
  have hJ : #J.1 = 16 := J.2
  rw [hJ] at s1 s3; rw [hP] at s2 s3
  have s4 : #(J.1ᶜ \ P) = #(J.1 ∩ P) - 3 := by omega
  rw [sum_sets (k := 17 - 1) fun B => if #(B ∩ J.1) = k then (zonal m #(B ∩ P) : ℝ) else 0]
  have key := sum_four J.1 P fun x y z w =>
    if x + y = k then if k + z + w = 16 then (zonal m (x + z) : ℝ) else 0 else 0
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
    rw [← sum_pick (16 - #(J.1 ∩ P)) x k fun _ => ∑ z ∈ range (12 - #(J.1 ∩ P) + 1), ((12 - #(J.1 ∩ P)).choose z : ℝ) *
      if k + z ≤ 16 then ((#(J.1 ∩ P) - 3).choose (16 - (k + z)) : ℝ) * zonal m (x + z) else 0]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    split_ifs
    · exact sum_congr rfl fun z _ => congrArg _ (sum_pick _ _ _ fun _ => (zonal m (x + z) : ℝ))
    · simp

/-- Each row of the table is an eigenvector of each matrix that reads only the overlap. -/
theorem eigen_sum {P : Finset (Fin 25)} (hP : #P = 12) (J : Sets 25 (17 - 1)) {m : ℕ} (hm : m < 10) (f : ℕ → ℝ) :
    ∑ B : Sets 25 (17 - 1), f #(B.1 ∩ J.1) * zonal m #(B.1 ∩ P) =
      (∑ k ∈ range 17, eigen m k * f k) * zonal m #(J.1 ∩ P) := by
  obtain ⟨-, -, s3, s4⟩ := sizes J.1 P
  have hJ : #J.1 = 16 := J.2
  have e : ∀ B : Sets 25 (17 - 1), f #(B.1 ∩ J.1) * zonal m #(B.1 ∩ P) =
      ∑ k ∈ range 17, f k * if #(B.1 ∩ J.1) = k then (zonal m #(B.1 ∩ P) : ℝ) else 0 := fun B => by
    have : #(B.1 ∩ J.1) ≤ 16 := hJ ▸ card_le_card inter_subset_right
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_range, if_pos (Nat.lt_succ_of_le this)]
  simp_rw [e]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_sum, around_sum hP, around_eq m hm _ (by omega) (by omega) k (mem_range.1 hk)]
  push_cast; ring

/-- The matrix of the even split reads only the overlap. -/
theorem even_sum (J J' : Sets 25 (17 - 1)) :
    ∑ S : Sets 25 17, ∑ i ∈ S.1, even S i J * even S i J' = entry #(J.1 ∩ J'.1) := by
  obtain ⟨s1, s2, s3, -⟩ := sizes J.1 J'.1
  have hJ : #J.1 = 16 := J.2
  have hJ' : #J'.1 = 16 := J'.2
  rw [hJ] at s1 s3; rw [hJ'] at s2 s3
  have s4 : #(J.1ᶜ \ J'.1) = #(J.1 ∩ J'.1) - 7 := by omega
  have e : ∀ S : Sets 25 17, ∑ i ∈ S.1, even S i J * even S i J' =
      #(S.1 ∩ (J.1ᶜ \ J'.1)) * (1 / #(S.1 \ J.1) * (1 / #(S.1 \ J'.1)) : ℝ) := fun S => by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_ite_mem]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ J.1 <;> by_cases h' : i ∈ J'.1 <;> simp [even, h, h']
  simp_rw [e]
  rw [sum_sets (k := 17) fun S => #(S ∩ (J.1ᶜ \ J'.1)) * (1 / #(S \ J.1) * (1 / #(S \ J'.1)) : ℝ)]
  have key := sum_four J.1 J'.1 fun x y z w =>
    if x + y + z + w = 17 then (w : ℝ) * (1 / (17 - (x + y) : ℕ) * (1 / (17 - (x + z) : ℕ))) else 0
  rw [s1, s2, s4] at key
  refine Eq.trans (sum_congr rfl fun B _ => ?_) (key.trans ?_)
  · obtain ⟨c1, c2, c3⟩ := card_cells J.1 J'.1 B
    rw [← c3, ← c1, ← c2]
    split_ifs with h
    · have t1 := card_sdiff_add_card_inter B J.1
      have t2 := card_sdiff_add_card_inter B J'.1
      rw [show #(B \ J.1) = 17 - #(B ∩ J.1) by omega, show #(B \ J'.1) = 17 - #(B ∩ J'.1) by omega]
    · rfl
  · unfold entry
    simp only [ch_eq, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero,
      Rat.cast_div, Rat.cast_one]
    exact sum_congr rfl fun x _ => congrArg _ (sum_congr rfl fun y _ => congrArg _ (sum_congr rfl fun z _ =>
      congrArg _ (sum_pick _ _ _ fun w => (w : ℝ) * (1 / (17 - (x + y) : ℕ) * (1 / (17 - (x + z) : ℕ))))))

end LowerBounds.Reject.Masked.Counts.BestPart
