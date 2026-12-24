import Graupel.Model.Statement
/-! # The mixing multiplies the sum of squares by 20,480

The first stage multiplies it by 20, since the two sequences form a complementary pair over each cycle of ten rows. Each
of the nine butterfly stages doubles it, since each partner map is one to one. The last step doubles it again. -/
noncomputable section
namespace Graupel.Model
open Finset Function Matrix

/-- The sum of squares of two arrays. -/
def pairNorm (m : ArrayPair) : ℤ := ∑ s, m.1 s ^ 2 + ∑ s, m.2 s ^ 2

/-! ## The first stage -/
/-- The stage on one cycle of ten rows, as a matrix on two vectors of length ten. -/
def golayMatrix : Matrix (Fin 10 ⊕ Fin 10) (Fin 10 ⊕ Fin 10) ℤ :=
  fromBlocks (.of fun r c => golay0 (c - r)) (.of fun r c => golay1 (c - r))
    (.of fun r c => -golay1 (r - c)) (.of fun r c => golay0 (r - c))
theorem golay_orthogonal : golayMatrixᵀ * golayMatrix = (20 : ℤ) • (1 : Matrix (Fin 10 ⊕ Fin 10) (Fin 10 ⊕ Fin 10) ℤ) := by
  decide +kernel
theorem golay_left (x y : Fin 10 → ℤ) (r : Fin 10) : (golayMatrix *ᵥ Sum.elim x y) (.inl r) =
    ∑ z : Fin 10, (golay0 z * x (r + z) + golay1 z * y (r + z)) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, golayMatrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Sum.elim_inl,
    Sum.elim_inr, of_apply, ← Finset.sum_add_distrib]
  exact (Equiv.sum_comp (Equiv.addLeft r) fun c => golay0 (c - r) * x c + golay1 (c - r) * y c).symm.trans
    (Finset.sum_congr rfl fun z _ => by simp)
theorem golay_right (x y : Fin 10 → ℤ) (r : Fin 10) : (golayMatrix *ᵥ Sum.elim x y) (.inr r) =
    ∑ z : Fin 10, (golay0 (-z) * y (r + z) - golay1 (-z) * x (r + z)) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, golayMatrix, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Sum.elim_inl,
    Sum.elim_inr, of_apply, ← Finset.sum_add_distrib]
  exact (Equiv.sum_comp (Equiv.addLeft r) fun c => -golay1 (r - c) * x c + golay0 (r - c) * y c).symm.trans
    (Finset.sum_congr rfl fun z _ => by simp; ring)
theorem golay_core (x y : Fin 10 → ℤ) :
    ∑ r : Fin 10, ((∑ z : Fin 10, (golay0 z * x (r + z) + golay1 z * y (r + z))) ^ 2 +
      (∑ z : Fin 10, (golay0 (-z) * y (r + z) - golay1 (-z) * x (r + z))) ^ 2) =
    20 * ∑ r : Fin 10, (x r ^ 2 + y r ^ 2) := by
  set w := Sum.elim x y
  have e : ∑ i, (golayMatrix *ᵥ w) i ^ 2 = 20 * ∑ i, w i ^ 2 := by
    have h : (golayMatrix *ᵥ w) ⬝ᵥ (golayMatrix *ᵥ w) = 20 * (w ⬝ᵥ w) := by
      rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, golay_orthogonal, vecMul_smul, vecMul_one, smul_dotProduct,
        smul_eq_mul]
    simpa [dotProduct, sq, Finset.mul_sum] using h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at e
  simp only [golay_left, golay_right, w, Sum.elim_inl, Sum.elim_inr] at e
  rw [Finset.sum_add_distrib, e, Finset.sum_add_distrib]

/-- Row `r` of the cycle `g` of ten rows. -/
def tenRow (g : Fin 2) (r : Fin 10) : Fin 20 := finProdFinEquiv (g, r)
theorem shift_tenRow (z : Fin 10) (g : Fin 2) (r : Fin 10) (c : Fin 256) : shiftRow z (tenRow g r, c) = (tenRow g (r + z), c) := by
  ext
  · simp only [shiftRow, tenRow, finProdFinEquiv_apply_val, Fin.val_add]; omega
  · rfl
theorem spot_sum (F : Spot → ℤ) : ∑ s, F s = ∑ g : Fin 2, ∑ c : Fin 256, ∑ r : Fin 10, F (tenRow g r, c) := by
  rw [Fintype.sum_prod_type, ← (finProdFinEquiv (m := 2) (n := 10)).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_comm
theorem golay_stage (t : ArrayPair) : pairNorm (golayStage t) = 20 * pairNorm t := by
  unfold pairNorm
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, spot_sum, spot_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [golayStage, shift_tenRow]
  exact golay_core (fun r => t.1 (tenRow g r, c)) (fun r => t.2 (tenRow g r, c))

/-! ## The butterfly stages -/
theorem partner_injective (k : Fin 9) : Injective (partner k) := by
  intro s u h
  unfold partner at h
  split_ifs at h
  · simp only [Prod.mk.injEq, rotate, Fin.ext_iff] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext (by omega))
  · simp only [Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  · simp only [Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
theorem butterfly_norm (m : ArrayPair) (k : Fin 9) : pairNorm (butterfly m k) = 2 * pairNorm m := by
  have p : ∑ s, m.2 (partner k s) ^ 2 = ∑ s, m.2 s ^ 2 :=
    (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (partner_injective k))).sum_comp fun s => m.2 s ^ 2
  unfold pairNorm butterfly
  simp only
  rw [← Finset.sum_add_distrib]
  calc _ = ∑ s, (2 * m.1 s ^ 2 + 2 * m.2 (partner k s) ^ 2) := Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p, mul_add]
theorem fold_norm (L : List (Fin 9)) (m : ArrayPair) : pairNorm (L.foldl butterfly m) = 2 ^ L.length * pairNorm m := by
  induction L generalizing m with
  | nil => simp
  | cons k L ih => rw [List.foldl_cons, ih, butterfly_norm, List.length_cons, pow_succ, mul_assoc]

/-- The same stage with the first sequence in place of the second, for a control. -/
def samePairMatrix : Matrix (Fin 10 ⊕ Fin 10) (Fin 10 ⊕ Fin 10) ℤ :=
  fromBlocks (.of fun r c => golay0 (c - r)) (.of fun r c => golay0 (c - r))
    (.of fun r c => -golay0 (r - c)) (.of fun r c => golay0 (r - c))
/-- Control: with that matrix the product is not 20 times the identity, so the check above depends on the pair. -/
theorem golay_control :
    samePairMatrixᵀ * samePairMatrix ≠ (20 : ℤ) • (1 : Matrix (Fin 10 ⊕ Fin 10) (Fin 10 ⊕ Fin 10) ℤ) := by
  decide +kernel

/-! ## The whole mixing -/
theorem four_norm (a b c d : Spot → ℤ) : ∑ s, (a s + c s) ^ 2 + ∑ s, (b s + d s) ^ 2 + ∑ s, (a s - c s) ^ 2 +
    ∑ s, (b s - d s) ^ 2 = 2 * ((∑ s, a s ^ 2 + ∑ s, b s ^ 2) + (∑ s, c s ^ 2 + ∑ s, d s ^ 2)) := by
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring
theorem mix_scales : MixScales := by
  intro t
  set m := (List.finRange 9).foldl butterfly (golayStage (t 0, t 1)) with hm
  set m' := (List.finRange 9).foldl butterfly (golayStage (t 2, t 3)) with hm'
  have h0 : pairNorm m = 2 ^ 9 * (20 * pairNorm (t 0, t 1)) := by rw [hm, fold_norm, golay_stage, List.length_finRange]
  have h1 : pairNorm m' = 2 ^ 9 * (20 * pairNorm (t 2, t 3)) := by rw [hm', fold_norm, golay_stage, List.length_finRange]
  have e : ∑ w, ∑ s, mix t w s ^ 2 = ∑ s, (m.1 s + m'.1 s) ^ 2 + ∑ s, (m.2 s + m'.2 s) ^ 2 + ∑ s, (m.1 s - m'.1 s) ^ 2 +
      ∑ s, (m.2 s - m'.2 s) ^ 2 := by
    rw [Fin.sum_univ_four]; rfl
  unfold pairNorm at h0 h1
  rw [e, four_norm, h0, h1, Fin.sum_univ_four]
  ring
end Graupel.Model
