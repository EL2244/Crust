import ExactSeeds.Proof.KeptPlan
/-! # The image of a fixed vector under a uniform matrix

The map from matrices to images is additive, so the image is uniform on its range. The range holds each vector whose six
elements vanish at the slots where all elements of the fixed vector vanish. -/
noncomputable section
namespace ExactSeeds.Proof.Kept
open Classical Finset Common Common.Regularity Common.Regularity.Ring Common.Regularity.Slots
open scoped BigOperators
attribute [local irreducible] ideal zeros

/-- If the range of an additive map holds a share 1/k of all values, a mean on images is at most k times the mean on all
values. -/
theorem expect_hom_le {X W : Type} [AddCommGroup X] [AddCommGroup W] [Fintype X] [Fintype W] (f : X →+ W) (T : Finset W)
    (hT : ∀ w ∈ T, w ∈ Set.range f) {k : ℝ} (hk : (Fintype.card W : ℝ) ≤ k * #T) (c : W) {Φ : W → ℝ}
    (hΦ : ∀ w, 0 ≤ Φ w) : 𝔼 x, Φ (c + f x) ≤ k * 𝔼 w, Φ w := by
  let S : Finset W := {w | w ∈ Set.range f}
  have hS : ∀ w, w ∈ S ↔ w ∈ Set.range f := fun w => by simp only [S, mem_filter, mem_univ, true_and]
  have hTS : (#T : ℝ) ≤ #S := by exact_mod_cast card_le_card fun w hw => (hS w).2 (hT w hw)
  have W0 : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have T0 : (0 : ℝ) ≤ #T := Nat.cast_nonneg _
  have k0 : 0 < k := by
    by_contra h
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) T0]
  have S0 : (0 : ℝ) < #S := by exact_mod_cast card_pos.2 ⟨0, (hS 0).2 ⟨0, f.map_zero⟩⟩
  have all : ∑ w ∈ S, Φ (c + w) ≤ ∑ w, Φ w :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun w _ _ => hΦ _).trans_eq
      (Equiv.sum_comp (Equiv.addLeft c) Φ)
  have s0 : 0 ≤ ∑ w, Φ w := sum_nonneg fun w _ => hΦ w
  rw [expect_hom f S hS fun w => Φ (c + w), expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ,
    mul_div_assoc', div_le_div_iff₀ S0 W0]
  calc (∑ w ∈ S, Φ (c + w)) * Fintype.card W ≤ (∑ w, Φ w) * (k * #S) :=
        mul_le_mul all (hk.trans (mul_le_mul_of_nonneg_left hTS k0.le)) W0.le s0
    _ = _ := by ring

theorem mem_zeros {y : Vec 5 Fq} {i : Fin 256} : i ∈ zeros y ↔ ∀ j, ev (rt i) (elt y j) = 0 := by
  simp only [zeros, mem_filter, mem_univ, true_and]

/-- Each vector that vanishes where y vanishes is an image of y. -/
theorem exists_app (y : Vec 5 Fq) (f : Fin 6 → Fin 256 → Fq) (hf : ∀ r, f r ∈ ideal (zeros y)ᶜ) :
    ∃ B : Mat, B.app y = eltE.symm f := by
  have hj : ∀ i, ∃ j, i ∉ zeros y → ev (rt i) (elt y j) ≠ 0 := fun i => by
    by_cases h : i ∈ zeros y
    · exact ⟨0, fun h' => (h' h).elim⟩
    · obtain ⟨j, hj⟩ := not_forall.1 (mt mem_zeros.2 h)
      exact ⟨j, fun _ => hj⟩
  choose J hJ using hj
  let B : Mat := fun r j => evE.symm fun i => if j = J i then ev (rt i) (f r) / ev (rt i) (elt y j) else 0
  refine ⟨B, ext_ev fun r i => ?_⟩
  have e : ∀ j, ev (rt i) (B r j) = if j = J i then ev (rt i) (f r) / ev (rt i) (elt y j) else 0 := fun j =>
    (evE_apply _ i).symm.trans (congrFun (evE.apply_symm_apply _) i)
  rw [show elt (eltE.symm f) r = f r from congrFun (eltE.apply_symm_apply f) r]
  simp only [ev_elt_app (rt_pow i), e, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  by_cases h : i ∈ zeros y
  · rw [mem_ideal.1 (hf r) i fun h' => mem_compl.1 h' h, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ (hJ i h)

/-- The number of vectors whose parts lie in a set. -/
theorem card_parts {V X : Type} {n : ℕ} (e : V ≃ (Fin n → X)) (S : Finset X) :
    #((Fintype.piFinset fun _ : Fin n => S).map e.symm.toEmbedding) = #S ^ n := by
  rw [card_map, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

theorem pow_split (Q : ℝ) {t : ℕ} (ht : t ≤ 256) : Q ^ (6 * 256) = Q ^ (6 * t) * (Q ^ (256 - t)) ^ 6 := by
  rw [← pow_mul, ← pow_add]
  exact congrArg (Q ^ ·) (by omega)

theorem card_funs {F : Type} [Fintype F] (n : ℕ) : (Fintype.card (Fin n → F) : ℝ) = (Fintype.card F : ℝ) ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

theorem card_all : (Fintype.card (Vec 6 Fq) : ℝ) = q ^ (6 * 256) := (card_funs (6 * 256)).trans (by rw [ZMod.card])

theorem reach : Reach := by
  intro y c Φ hΦ
  have t : #(zeros y) ≤ 256 := (card_le_univ _).trans_eq (Fintype.card_fin 256)
  have h := expect_hom_le (appLeft y) ((Fintype.piFinset fun _ : Fin 6 => ideal (zeros y)ᶜ).map eltE.symm.toEmbedding)
    (fun w hw => by
      obtain ⟨f, hf, e⟩ := mem_map.1 hw
      obtain ⟨B, hB⟩ := exists_app y f (Fintype.mem_piFinset.1 hf)
      exact ⟨B, hB.trans e⟩) (k := q ^ (6 * #(zeros y))) (by
      rw [card_parts, idealCard, card_compl, Fintype.card_fin, card_all, Nat.cast_pow, Nat.cast_pow]
      exact (pow_split _ t).le) c hΦ
  exact h

end ExactSeeds.Proof.Kept
