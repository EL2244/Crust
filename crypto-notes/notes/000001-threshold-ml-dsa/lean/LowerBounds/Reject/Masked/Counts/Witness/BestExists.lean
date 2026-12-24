import LowerBounds.Reject.Masked.Counts.Witness.BestParts
/-! # A best sharing exists

The sum of `x xᵀ` over the vectors of the even split does not change under a permutation of the parties. So its positive
root does not change either, and has a constant diagonal. -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness
namespace Even
open Finset Matrix
open LowerBounds.Reject.Masked.Counts
open scoped MatrixOrder

variable {N T : ℕ}

/-- A permutation of the parties moves the sets of `k` parties. -/
def move (σ : Equiv.Perm (Fin N)) (k : ℕ) : Sets N k ≃ Sets N k :=
  σ.finsetCongr.subtypeEquiv fun J => by simp

theorem move_val (σ : Equiv.Perm (Fin N)) {k : ℕ} (J : Sets N k) : (move σ k J).1 = J.1.map σ.toEmbedding := rfl

theorem even_move (σ : Equiv.Perm (Fin N)) (S : Sets N T) (i : Fin N) (J : Sets N (T - 1)) :
    even (move σ T S) (σ i) (move σ _ J) = even S i J := by
  simp only [even, move_val, ← Finset.map_sdiff, card_map, mem_map_equiv, Equiv.symm_apply_apply]

/-- The sum of `x xᵀ` over the vectors of the even split. -/
def gram (N T : ℕ) : Matrix (Sets N (T - 1)) (Sets N (T - 1)) ℝ :=
  ∑ S : Sets N T, ∑ i ∈ S.1, vecMulVec (even S i) (even S i)

theorem gram_apply (J J' : Sets N (T - 1)) : gram N T J J' = ∑ S : Sets N T, ∑ i ∈ S.1, even S i J * even S i J' := by
  simp [gram, Matrix.sum_apply, vecMulVec_apply]

theorem gram_psd : (gram N T).PosSemidef :=
  posSemidef_sum _ fun S _ => posSemidef_sum _ fun i _ => by simpa using posSemidef_vecMulVec_self_star (even S i)

theorem gram_move (σ : Equiv.Perm (Fin N)) : (gram N T).submatrix (move σ _) (move σ _) = gram N T := by
  ext J J'
  rw [submatrix_apply, gram_apply, gram_apply, ← (move σ T).sum_comp]
  refine sum_congr rfl fun S _ => ?_
  rw [move_val, sum_map]
  exact sum_congr rfl fun i _ => by rw [Equiv.coe_toEmbedding, even_move, even_move]

theorem root_move (σ : Equiv.Perm (Fin N)) :
    (CFC.sqrt (gram N T)).submatrix (move σ _) (move σ _) = CFC.sqrt (gram N T) := by
  refine (CFC.sqrt_unique ?_ ((CFC.sqrt_nonneg (gram N T)).posSemidef.submatrix _).nonneg).symm
  rw [submatrix_mul_equiv, CFC.sqrt_mul_sqrt_self _ gram_psd.nonneg, gram_move]

theorem root_diag (J J' : Sets N (T - 1)) : CFC.sqrt (gram N T) J J = CFC.sqrt (gram N T) J' J' := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq J'.1 J.1 (J'.2.trans J.2.symm)
  obtain rfl : J = move σ _ J' := Subtype.ext hσ.symm
  exact congrFun (congrFun (root_move σ) J') J'

theorem gram_ne (hT : 1 ≤ T) (hN : T ≤ N) : ∃ J, gram N T J J ≠ 0 := by
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := T) (by simpa using hN)
  obtain ⟨t, -, ht⟩ := exists_subset_card_eq (s := s) (n := T - 1) (by omega)
  obtain ⟨i, hi⟩ := sdiff_nonempty hT ⟨s, hs⟩ ⟨t, ht⟩
  refine ⟨⟨t, ht⟩, fun h => ?_⟩
  rw [gram_apply] at h
  have h1 := (sum_eq_zero_iff_of_nonneg fun S _ => sum_nonneg fun i _ => mul_self_nonneg _).1 h ⟨s, hs⟩ (mem_univ _)
  have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h1 i (mem_sdiff.1 hi).1
  have hp : (0 : ℝ) < #(s \ t) := by exact_mod_cast card_pos.2 ⟨i, hi⟩
  rw [mul_self_eq_zero, even, if_neg (mem_sdiff.1 hi).2] at h2
  exact (one_div_pos.2 hp).ne' h2

theorem exists_vectors (hT : 1 ≤ T) (hN : T ≤ N) :
    ∃ ψ : Sets N (T - 1) → Fin (Fintype.card (Sets N (T - 1))) → ℝ, Best ψ := by
  set G := CFC.sqrt (gram N T) with hG
  set Q := CFC.sqrt G with hQ
  have hGG : G * G = gram N T := CFC.sqrt_mul_sqrt_self _ gram_psd.nonneg
  have hQQ : Q * Q = G := CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg _)
  have hs : ∀ J J', Q J' J = Q J J' := fun J J' => by
    simpa using (CFC.sqrt_nonneg G).posSemidef.1.apply J J'
  have hq : ∀ J J', ∑ k, Q J k * Q J' k = G J J' := fun J J' => by
    rw [← hQQ, mul_apply]; exact sum_congr rfl fun k _ => by rw [hs k J']
  obtain ⟨J₀, h₀⟩ := gram_ne hT hN
  have hd : 0 < G J₀ J₀ := by
    refine lt_of_le_of_ne (CFC.sqrt_nonneg _).posSemidef.diag_nonneg fun h => h₀ ?_
    have hz : ∀ k, Q J₀ k = 0 := fun k => mul_self_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg _).1 ((hq J₀ J₀).trans h.symm) k (mem_univ _))
    rw [← hGG, mul_apply]
    simp [← hq, hz]
  have hψ : ∀ J J', (fun k => Q J ((Fintype.equivFin _).symm k) / √(G J₀ J₀)) ⬝ᵥ
      (fun k => Q J' ((Fintype.equivFin _).symm k) / √(G J₀ J₀)) = G J J' / G J₀ J₀ := fun J J' => by
    rw [dotProduct, (Fintype.equivFin _).symm.sum_comp fun k => Q J k / √(G J₀ J₀) * (Q J' k / √(G J₀ J₀)), ← hq J J',
      sum_div]
    exact sum_congr rfl fun k _ => by rw [div_mul_div_comm, Real.mul_self_sqrt hd.le]
  refine ⟨fun J k => Q J ((Fintype.equivFin _).symm k) / √(G J₀ J₀), fun J => ?_, 1 / G J₀ J₀ ^ 2, fun J J' => ?_⟩
  · rw [hψ, hG, root_diag J J₀, div_self hd.ne']
  · simp only [hψ]
    rw [← gram_apply, ← hGG, mul_apply, mul_sum]
    exact sum_congr rfl fun k _ => by ring

end Even

/-- A best sharing exists for each threshold. -/
theorem exists_best (N T : ℕ) (hT : 1 ≤ T) (hN : T ≤ N) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Counts.Sets N (T - 1) → Fin M → ℝ), Counts.Sharing a ψ ∧ Counts.Best ψ := by
  obtain ⟨ψ, hb⟩ := Even.exists_vectors hT hN
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) (n := T) (by simpa using hN)
  choose u hu using fun h => Even.products_of_best hb ⟨s, hs⟩ (s.orderEmbOfFin_mem hs h)
  refine ⟨_, ∑ h, u h, ψ, fun J => ⟨?_, (hb.1 J).le⟩, hb⟩
  simp only [sum_dotProduct, hu]
  exact Even.sum_even hT ⟨s, hs⟩ J

end LowerBounds.Reject.Masked.Witness
