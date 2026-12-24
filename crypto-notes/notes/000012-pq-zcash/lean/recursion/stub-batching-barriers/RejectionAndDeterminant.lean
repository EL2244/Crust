import Mathlib
/-! # The rejection step of Theorem 7(a), and a bound on determinants.
The rejection step is the bimodal one of Ducas, Durmus, Lepoint and Lyubashevsky (ePrint 2013/383). -/
open Finset BigOperators Module
open scoped RealInnerProductSpace
namespace TicketKeepRank

section keep
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def g (s : ℝ) (u : E) : ℝ := Real.exp (-‖u‖ ^ 2 / (2 * s ^ 2))
noncomputable def keep (s Mr : ℝ) (P z : E) : ℝ :=
  Real.exp (‖P‖ ^ 2 / (2 * s ^ 2)) / (Mr * Real.cosh (⟪z, P⟫ / s ^ 2))

/-- Averaging the hidden sign b, Pr[z, keep] = g(z)/Mr, which does not depend on P. -/
theorem keep_law (s Mr : ℝ) (hs : s ≠ 0) (hM : Mr ≠ 0) (P z : E) :
    (g s (z - P) * keep s Mr P z + g s (z - -P) * keep s Mr (-P) z) / 2 = g s z / Mr := by
  have hc := (Real.cosh_pos (⟪z, P⟫ / s ^ 2)).ne'
  have e1 : g s (z - P) * Real.exp (‖P‖ ^ 2 / (2 * s ^ 2)) = g s z * Real.exp (⟪z, P⟫ / s ^ 2) := by
    simp only [g, ← Real.exp_add, norm_sub_sq_real]; congr 1; field_simp; ring
  have e2 : g s (z + P) * Real.exp (‖P‖ ^ 2 / (2 * s ^ 2)) = g s z * Real.exp (-(⟪z, P⟫ / s ^ 2)) := by
    simp only [g, ← Real.exp_add, norm_add_sq_real]; congr 1; field_simp; ring
  simp only [keep, sub_neg_eq_add, norm_neg, inner_neg_right, neg_div, Real.cosh_neg, ← mul_div_assoc,
    e1, e2]
  rw [← add_div, ← mul_add, show Real.exp (⟪z, P⟫ / s ^ 2) + Real.exp (-(⟪z, P⟫ / s ^ 2))
    = 2 * Real.cosh (⟪z, P⟫ / s ^ 2) by rw [Real.cosh_eq]; ring]
  generalize Real.cosh (⟪z, P⟫ / s ^ 2) = c at *
  field_simp

/-- The keep ratio is a probability when 2 s² ln Mr ≥ |P|². -/
theorem keep_le_one (s Mr : ℝ) (hs : s ≠ 0) (hM : 0 < Mr) (P z : E)
    (h : ‖P‖ ^ 2 ≤ 2 * s ^ 2 * Real.log Mr) : keep s Mr P z ≤ 1 := by
  have hc := Real.one_le_cosh (⟪z, P⟫ / s ^ 2)
  have h1 : Real.exp (‖P‖ ^ 2 / (2 * s ^ 2)) ≤ Mr := by
    rw [← Real.exp_log hM]; apply Real.exp_le_exp.2
    rw [div_le_iff₀ (by positivity)]; linarith
  unfold keep
  rw [div_le_one (by positivity)]; nlinarith

/-- keep is even under (U,b) -> (-U,-b), so b stays uniform after a rejection. -/
theorem keep_even (s Mr : ℝ) (P u : E) :
    g s (-u) * keep s Mr (-P) (-u + -P) = g s u * keep s Mr P (u + P) := by
  simp only [g, keep, norm_neg, ← neg_add, inner_neg_neg]
end keep

/-- Divisibility: q^(r-n) divides det(S C + q K), S r×n, C n×r. -/
theorem det_pow_dvd {r n : Type} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n] (q : ℤ)
    (S : Matrix r n ℤ) (C : Matrix n r ℤ) (K : Matrix r r ℤ) :
    q ^ (Fintype.card r - Fintype.card n) ∣ (S * C + q • K).det := by
  have e : (S * C + q • K).det = (Matrix.fromBlocks (q • K) S (-C) 1).det := by
    rw [Matrix.det_fromBlocks_one₂₂]; congr 1; simp [add_comm]
  rw [e, Matrix.det_apply']
  refine dvd_sum fun σ _ => Dvd.dvd.mul_left ?_ _
  rw [Fintype.prod_sum_type]
  refine Dvd.dvd.mul_right ?_ _
  let T : Finset r := univ.filter fun i => (σ (Sum.inl i)).isLeft
  have hT : Fintype.card r - Fintype.card n ≤ T.card := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset r))
      (fun i => (σ (Sum.inl i)).isLeft = true)
    have h2 : (univ.filter fun i : r => ¬ (σ (Sum.inl i)).isLeft = true).card
        ≤ ((univ : Finset n).map ⟨(Sum.inr : n → r ⊕ n), Sum.inr_injective⟩).card := by
      refine card_le_card_of_injOn (fun i => σ (Sum.inl i)) ?_ ?_
      · intro i hi
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
        rcases h : σ (Sum.inl i) with a | a
        · simp [h] at hi
        · simp [h]
      · intro i _ j _ h; exact Sum.inl_injective (σ.injective h)
    simp only [card_map, card_univ] at h1 h2
    show _ ≤ (univ.filter fun i : r => (σ (Sum.inl i)).isLeft = true).card
    omega
  refine (pow_dvd_pow q hT).trans ?_
  refine Dvd.dvd.trans ?_ (prod_dvd_prod_of_subset T univ _ (subset_univ _))
  rw [← prod_const]
  refine prod_dvd_prod_of_dvd _ _ fun i hi => ?_
  simp only [T, mem_filter, mem_univ, true_and] at hi
  rcases h : σ (Sum.inl i) with a | a
  · exact Dvd.intro (K a i) rfl
  · simp [h] at hi

/-- Hadamard for bounded entries. -/
theorem hadamard (r : ℕ) (Y : Matrix (Fin r) (Fin r) ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i j, |Y i j| ≤ B) : |Y.det| ≤ (B * Real.sqrt r) ^ r := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin r)) = r) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin r) ℝ
  let v : Fin r → EuclideanSpace ℝ (Fin r) := fun j => WithLp.toLp 2 fun i => Y i j
  have h1 := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [Orientation.volumeForm_robust' _ b, Basis.det_apply] at h1
  have e : b.toBasis.toMatrix v = Y := by ext i j; simp [Basis.toMatrix_apply, b, v]
  rw [e] at h1
  refine h1.trans ?_
  calc ∏ j, ‖v j‖ ≤ ∏ _j : Fin r, (B * Real.sqrt r) := by
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
        rw [EuclideanSpace.norm_eq]
        apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        calc ∑ i, ‖v j i‖ ^ 2 ≤ ∑ _i : Fin r, B ^ 2 :=
              sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
          _ = _ := by simp [mul_comm]
    _ = _ := by simp

/-- A nonzero r-minor Y = S C + q K with |entries| ≤ B gives q^(r-n) ≤ (B sqrt r)^r.
This is the determinant step of the rank lemma in notes/delivery/lattice-building-blocks.md. -/
theorem minor_det_bound (r n : ℕ) (q B : ℕ) (S : Matrix (Fin r) (Fin n) ℤ) (C : Matrix (Fin n) (Fin r) ℤ)
    (K : Matrix (Fin r) (Fin r) ℤ) (hne : (S * C + (q : ℤ) • K).det ≠ 0)
    (hB : ∀ i j, |(S * C + (q : ℤ) • K) i j| ≤ B) :
    (q : ℝ) ^ (r - n) ≤ (B * Real.sqrt r) ^ r := by
  have h1 := det_pow_dvd (q : ℤ) S C K
  simp only [Fintype.card_fin] at h1
  generalize S * C + (q : ℤ) • K = Y at *
  have h2 : (q : ℤ) ^ (r - n) ≤ |Y.det| := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 h1)
  have h3 := hadamard r (Y.map (Int.cast : ℤ → ℝ)) B (by positivity)
    (fun i j => by simp only [Matrix.map_apply]; exact_mod_cast hB i j)
  rw [← Int.cast_det] at h3
  refine le_trans ?_ h3
  exact_mod_cast h2

/-- non-vacuity of minor_det_bound: r=2, n=1, q=5, B=2, Y = [[1,2],[2,-1]], det = -5. -/
example : ((!![1; 2] : Matrix (Fin 2) (Fin 1) ℤ) * (!![1, 2] : Matrix (Fin 1) (Fin 2) ℤ) + ((5:ℕ):ℤ) • !![0, 0; 0, -1]).det = -5 := by
  simp [Matrix.det_fin_two, Matrix.mul_apply]
example : ‖(1:ℝ)‖ ^ 2 ≤ 2 * (1:ℝ) ^ 2 * Real.log (Real.exp 1) := by simp

#print axioms keep_law
#print axioms keep_le_one
#print axioms keep_even
#print axioms det_pow_dvd
#print axioms hadamard
#print axioms minor_det_bound
end TicketKeepRank
