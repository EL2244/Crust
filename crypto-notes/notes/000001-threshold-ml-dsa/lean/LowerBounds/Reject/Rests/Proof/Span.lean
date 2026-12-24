import LowerBounds.Reject.Rests.Proof.Defs
/-! # Projections on spans that move measurably -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory Real Finset Submodule
open LowerBounds.Reject.Masked
open scoped InnerProductSpace

variable {β : Type} [Fintype β]

theorem proj_sup (V : Submodule ℝ (Euc β)) (x z : Euc β) : (V ⊔ ℝ ∙ x).starProjection z = V.starProjection z +
    (⟪x - V.starProjection x, z⟫_ℝ / ‖x - V.starProjection x‖ ^ 2) • (x - V.starProjection x) := by
  set r := x - V.starProjection x with hr
  have r0 : ∀ u ∈ V, ⟪u, r⟫_ℝ = 0 := V.sub_starProjection_mem_orthogonal x
  have hV : ∀ u ∈ V, ⟪u, z - (V.starProjection z + (⟪r, z⟫_ℝ / ‖r‖ ^ 2) • r)⟫_ℝ = 0 := fun u hu => by
    rw [← sub_sub, inner_sub_right, V.sub_starProjection_mem_orthogonal z u hu, real_inner_smul_right, r0 u hu]; ring
  refine eq_starProjection_of_mem_orthogonal (add_mem (mem_sup_left (V.starProjection_apply_mem z)) (smul_mem _ _ (sub_mem
    (mem_sup_right (mem_span_singleton_self x)) (mem_sup_left (V.starProjection_apply_mem x))))) fun u hu => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 hu
  obtain ⟨t, rfl⟩ := mem_span_singleton.1 hb
  rw [inner_add_left, hV a ha, real_inner_smul_left, show x = r + V.starProjection x by rw [hr, sub_add_cancel],
    inner_add_left, hV _ (V.starProjection_apply_mem _), inner_sub_right, inner_add_right, real_inner_comm,
    real_inner_comm (V.starProjection z), r0 _ (V.starProjection_apply_mem z), real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rcases eq_or_ne r 0 with h | h
  · simp [h]
  · rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h))]; ring

theorem measurable_span {Ω ι : Type} [MeasurableSpace Ω] {a : ι → Ω → Euc β} (ha : ∀ i, Measurable (a i)) (s : Finset ι) :
    Measurable fun p : Ω × Euc β => (span ℝ ((fun i => a i p.1) '' s)).starProjection p.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [coe_empty, Set.image_empty, span_empty, starProjection_bot]; exact measurable_const
  | insert i s _ ih =>
    simp only [coe_insert, Set.image_insert_eq, span_insert, sup_comm (ℝ ∙ _), proj_sup]
    have h1 : Measurable fun p : Ω × Euc β => a i p.1 - (span ℝ ((fun i => a i p.1) '' s)).starProjection (a i p.1) := by
      have := ih.comp (measurable_fst.prodMk ((ha i).comp measurable_fst) : Measurable fun p : Ω × Euc β => (p.1, a i p.1))
      exact ((ha i).comp measurable_fst).sub this
    exact ih.add (((h1.inner measurable_snd).div (h1.norm.pow_const 2)).smul h1)

theorem proj_inf {V W : Submodule ℝ (Euc β)} (h : V ≤ W) (x : Euc β) :
    (W ⊓ Vᗮ).starProjection x = W.starProjection x - V.starProjection x := by
  have e : V.starProjection (W.starProjection x) = V.starProjection x :=
    congrArg (· x) (congrArg DFunLike.coe (starProjection_comp_starProjection_of_le h))
  refine eq_starProjection_of_mem_orthogonal ⟨sub_mem (W.starProjection_apply_mem x) (h (V.starProjection_apply_mem x)),
    e ▸ V.sub_starProjection_mem_orthogonal _⟩ fun u hu => ?_
  rw [← sub_add, inner_add_right, W.sub_starProjection_mem_orthogonal x u hu.1, real_inner_comm,
    hu.2 _ (V.starProjection_apply_mem x), add_zero]

theorem norm_inf {V W : Submodule ℝ (Euc β)} (h : V ≤ W) (x : Euc β) :
    ‖(W ⊓ Vᗮ).starProjection x‖ ^ 2 = ‖W.starProjection x‖ ^ 2 - ‖V.starProjection x‖ ^ 2 := by
  have h1 := ((W ⊓ Vᗮ).starProjection_apply_mem x).2 _ (V.starProjection_apply_mem x)
  rw [eq_sub_iff_add_eq, eq_add_of_sub_eq (proj_inf h x).symm, norm_add_sq_real, real_inner_comm, h1]; ring

theorem proj_le {V : Submodule ℝ (Euc β)} {x : Euc β} {c : ℝ} (hc : 0 ≤ c) (h : ∀ y ∈ V, ⟪x, y⟫_ℝ ^ 2 ≤ c * ‖y‖ ^ 2) :
    ‖V.starProjection x‖ ^ 2 ≤ c := by
  have h1 := h _ (V.starProjection_apply_mem x)
  have h2 := V.starProjection_inner_eq_zero x _ (V.starProjection_apply_mem x)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at h2
  rw [h2] at h1
  rcases (sq_nonneg ‖V.starProjection x‖).eq_or_lt with h0 | h0
  · rwa [← h0]
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h0

end LowerBounds.Reject.Rests
