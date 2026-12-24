import LowerBounds.Reject.Masked.Proof.Normal
import LowerBounds.Reject.Gauss.Proof.Laplace
/-! # The Laplace transform of the squared length of a linear image

Along suitable axes the squared length `‖B z‖²` of a normal vector's image is a weighted sum of squares of independent
standard normals. The weights lie under the stretch of `B` and sum to `frob B`. -/
noncomputable section
namespace LowerBounds.Reject.Masked.Laplace
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal InnerProductSpace

variable {α β : Type} [Fintype α] [Fintype β]

theorem frob_nonneg (B : Euc β →L[ℝ] Euc α) : 0 ≤ frob B := sum_nonneg fun _ _ => sq_nonneg _

/-- The transform is a product over the axes, at either sign. -/
theorem exists_weights (B : Euc β →L[ℝ] Euc α) {l : ℝ} (hl : ∀ z, ‖B z‖ ^ 2 ≤ l * ‖z‖ ^ 2) :
    ∃ e : β → ℝ, (∀ i, 0 ≤ e i ∧ e i ≤ l) ∧ ∑ i, e i = frob B ∧
      (Integrable (fun z => ‖B z‖ ^ 2) (normal β) ∧ ∫ z, ‖B z‖ ^ 2 ∂normal β = frob B) ∧
      ∀ s : ℝ, (∀ i, 0 < 1 + 2 * (s * e i)) → Integrable (fun z => exp (-(s * ‖B z‖ ^ 2))) (normal β) ∧
        ∫ z, exp (-(s * ‖B z‖ ^ 2)) ∂normal β = ∏ i, (1 + 2 * (s * e i)) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨b, hb, hs⟩ := exists_axes B
  have hsum : ∀ x : β → ℝ, ‖B (∑ i, x i • b i)‖ ^ 2 = ∑ i, ‖B (b i)‖ ^ 2 * x i ^ 2 := fun x => by
    rw [← real_inner_self_eq_norm_sq, map_sum, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum, sum_eq_single i (fun j _ hj => by
      rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, hb hj.symm]; ring) (by simp),
      map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hφ : Measurable fun x : β → ℝ => ∑ i, x i • b i := by fun_prop
  have hmap : normal β = (Measure.pi fun _ : β => gaussianReal 0 1).map fun x => ∑ i, x i • b i :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have h2 : Integrable (fun w : ℝ => w ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have hev : ∀ i : β, MeasurePreserving (Function.eval i) (Measure.pi fun _ : β => gaussianReal 0 1) (gaussianReal 0 1) :=
    fun i => measurePreserving_eval _ i
  have hsq : ∀ i : β, Integrable (fun x : β → ℝ => ‖B (b i)‖ ^ 2 * x i ^ 2) (Measure.pi fun _ => gaussianReal 0 1) :=
    fun i => ((hev i).integrable_comp_of_integrable h2).const_mul _
  have hm2 : Measurable fun z : Euc β => ‖B z‖ ^ 2 := by fun_prop
  refine ⟨fun i => ‖B (b i)‖ ^ 2, fun i => ⟨sq_nonneg _, by simpa [b.orthonormal.1 i] using hl (b i)⟩, hs, ⟨?_, ?_⟩,
    fun s h => ?_⟩
  · rw [hmap, integrable_map_measure hm2.aestronglyMeasurable hφ.aemeasurable]
    simp only [Function.comp_def, hsum]
    exact integrable_finsetSum _ fun i _ => hsq i
  · rw [hmap, integral_map hφ.aemeasurable hm2.aestronglyMeasurable]
    simp_rw [hsum]
    rw [integral_finsetSum _ fun i _ => hsq i, ← hs]
    refine sum_congr rfl fun i _ => ?_
    have e1 : ∫ x : β → ℝ, x i ^ 2 ∂(Measure.pi fun _ => gaussianReal 0 1) = ∫ w, w ^ 2 ∂gaussianReal 0 1 := by
      have := integral_map (hev i).aemeasurable (f := fun w : ℝ => w ^ 2) (by fun_prop)
      rw [(hev i).map_eq] at this
      exact this.symm
    have e2 : ∫ w, w ^ 2 ∂gaussianReal 0 1 = 1 := by
      have := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id.aemeasurable] at this
      simpa using this
    rw [integral_const_mul, e1, e2, mul_one]
  have hm : Measurable fun z : Euc β => exp (-(s * ‖B z‖ ^ 2)) := by fun_prop
  have e : ∫ z, exp (-(s * ‖B z‖ ^ 2)) ∂normal β = ∏ i, (1 + 2 * (s * ‖B (b i)‖ ^ 2)) ^ (-(1 / 2) : ℝ) := by
    rw [hmap, integral_map hφ.aemeasurable hm.aestronglyMeasurable]
    simp_rw [hsum, mul_sum, ← sum_neg_distrib, exp_sum, ← mul_assoc]
    rw [integral_fintype_prod_eq_prod (fun i (w : ℝ) => exp (-(s * ‖B (b i)‖ ^ 2 * w ^ 2)))]
    exact prod_congr rfl fun i _ => by rw [Gauss.laplace_one' (h i), mul_assoc]
  exact ⟨Integrable.of_integral_ne_zero (e ▸ (prod_pos fun i _ => rpow_pos_of_pos (h i) _).ne'), e⟩

theorem integrable_decay (B : Euc β →L[ℝ] Euc α) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun z => exp (-(t * ‖B z‖ ^ 2))) (normal β) :=
  (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]; positivity)

/-- The transform lies under that of `l` times a chi-square with `frob B / l` degrees of freedom. -/
theorem decay_le (B : Euc β →L[ℝ] Euc α) {l t : ℝ} (hl0 : 0 < l) (hl : ∀ z, ‖B z‖ ^ 2 ≤ l * ‖z‖ ^ 2) (ht : 0 ≤ t) :
    ∫ z, exp (-(t * ‖B z‖ ^ 2)) ∂normal β ≤ (1 + 2 * t * l) ^ (-(frob B / (2 * l))) := by
  obtain ⟨e, he, hs, -, h⟩ := exists_weights B hl
  have hp : ∀ i, 0 < 1 + 2 * (t * e i) := fun i => by have := (he i).1; positivity
  have hb : 0 < 1 + 2 * t * l := by positivity
  rw [(h t hp).2]
  calc ∏ i, (1 + 2 * (t * e i)) ^ (-(1 / 2) : ℝ) ≤ ∏ i, (1 + 2 * t * l) ^ (-(e i / (2 * l))) := by
        refine prod_le_prod₀ (fun i _ => rpow_nonneg (hp i).le _) fun i _ => ?_
        have h0 := (he i).1
        rw [show -(e i / (2 * l)) = e i / l * -(1 / 2) by field_simp, rpow_mul hb.le]
        refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
        refine (Gauss.rpow_le_tangent hb.le (by positivity) ((div_le_one hl0).2 (he i).2)).trans (le_of_eq ?_)
        field_simp; ring
    _ = _ := by rw [← rpow_sum_of_pos hb, sum_neg_distrib, ← hs, sum_div]

/-- The same to second order in `t`. -/
theorem decay_le_exp (B : Euc β →L[ℝ] Euc α) {l t : ℝ} (hl : ∀ z, ‖B z‖ ^ 2 ≤ l * ‖z‖ ^ 2) (ht : 0 ≤ t) :
    ∫ z, exp (-(t * ‖B z‖ ^ 2)) ∂normal β ≤ exp (-(t * frob B) + t ^ 2 * l * frob B) := by
  obtain ⟨e, he, hs, -, h⟩ := exists_weights B hl
  have hp : ∀ i, 0 < 1 + 2 * (t * e i) := fun i => by have := (he i).1; positivity
  rw [(h t hp).2, ← hs, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, exp_sum]
  refine prod_le_prod₀ (fun i _ => rpow_nonneg (hp i).le _) fun i _ => ?_
  have h0 : 0 ≤ t * e i := mul_nonneg ht (he i).1
  have h1 := Real.le_log_one_add_of_nonneg (x := 2 * (t * e i)) (by positivity)
  have h2 : 2 * (t * e i) - 2 * (t * e i) ^ 2 ≤ 2 * (2 * (t * e i)) / (2 * (t * e i) + 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg h0 (sq_nonneg (t * e i))]
  have h3 : (t * e i) ^ 2 ≤ t ^ 2 * l * e i := by
    nlinarith [mul_le_mul_of_nonneg_left (he i).2 (mul_nonneg (sq_nonneg t) (he i).1)]
  rw [rpow_def_of_pos (hp i), exp_le_exp]
  linarith

/-- The transform at the other sign. -/
theorem growth_le (B : Euc β →L[ℝ] Euc α) {l t : ℝ} (hl : ∀ z, ‖B z‖ ^ 2 ≤ l * ‖z‖ ^ 2) (ht : 0 ≤ t) (h1 : 2 * t * l < 1) :
    Integrable (fun z => exp (t * ‖B z‖ ^ 2)) (normal β) ∧
      ∫ z, exp (t * ‖B z‖ ^ 2) ∂normal β ≤ exp (t * frob B / (1 - 2 * t * l)) := by
  obtain ⟨e, he, hs, -, h⟩ := exists_weights B hl
  have hq : ∀ i, 1 - 2 * t * l ≤ 1 + 2 * (-t * e i) := fun i => by nlinarith [mul_le_mul_of_nonneg_left (he i).2 ht]
  have hp : ∀ i, 0 < 1 + 2 * (-t * e i) := fun i => (sub_pos.2 h1).trans_le (hq i)
  obtain ⟨hi, e1⟩ := h (-t) hp
  simp only [neg_mul, neg_neg] at hi e1 hp hq
  refine ⟨hi, ?_⟩
  rw [e1, ← hs, mul_sum, sum_div, exp_sum]
  refine prod_le_prod₀ (fun i _ => rpow_nonneg (hp i).le _) fun i _ => ?_
  have h0 : 0 ≤ t * e i := mul_nonneg ht (he i).1
  have h2 := Real.one_sub_inv_le_log_of_pos (hp i)
  have h3 : (1 + 2 * -(t * e i))⁻¹ - 1 = 2 * (t * e i / (1 + 2 * -(t * e i))) := by
    rw [sub_eq_iff_eq_add, ← mul_div_assoc, div_add_one (hp i).ne', inv_eq_one_div]
    congr 1; ring
  have h4 : t * e i / (1 + 2 * -(t * e i)) ≤ t * e i / (1 - 2 * t * l) :=
    div_le_div_of_nonneg_left h0 (sub_pos.2 h1) (hq i)
  rw [rpow_def_of_pos (hp i), exp_le_exp]
  linarith

theorem mean_sq (B : Euc β →L[ℝ] Euc α) :
    Integrable (fun z => ‖B z‖ ^ 2) (normal β) ∧ ∫ z, ‖B z‖ ^ 2 ∂normal β = frob B :=
  (exists_weights B (l := ‖B‖ ^ 2) fun z => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm z) 2).choose_spec.2.2.1

/-- A function of the part in `U` and a function of the rest are independent. -/
theorem integral_split (U : Submodule ℝ (Euc β)) {f g : Euc β → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h1 : ∀ x y, f (mix U x y) = f y) (h2 : ∀ x y, g (mix U x y) = g x) :
    ∫ z, f z * g z ∂normal β = (∫ z, f z ∂normal β) * ∫ z, g z ∂normal β := by
  have hp : MeasurePreserving (fun p : Euc β × Euc β => mix U p.1 p.2) ((normal β).prod (normal β)) (normal β) :=
    measurePreserving_fst.comp (preserving_mix U)
  have e := integral_map (μ := (normal β).prod (normal β)) hp.aemeasurable (f := fun z => f z * g z)
    (hf.mul hg).aestronglyMeasurable
  rw [hp.map_eq] at e
  rw [e]
  simp_rw [h1, h2, mul_comm (f _)]
  rw [integral_prod_mul, mul_comm]

/-- Maps that read orthogonal parts of `z`: the transform of the sum of the squared lengths is the product of the
transforms. -/
theorem decay_blocks {ι : Type} [DecidableEq ι] (s : Finset ι) (B : ι → Euc β →L[ℝ] Euc α) (Z : ι → Submodule ℝ (Euc β))
    (hZ : Pairwise fun i j => Z i ⟂ Z j) (hB : ∀ i, ∀ z ∈ (Z i)ᗮ, B i z = 0) (t : ℝ) :
    ∫ z, exp (-(t * ∑ i ∈ s, ‖B i z‖ ^ 2)) ∂normal β = ∏ i ∈ s, ∫ z, exp (-(t * ‖B i z‖ ^ 2)) ∂normal β := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [sum_insert hi, mul_add, neg_add, exp_add]
    rw [prod_insert hi, ← ih]
    refine integral_split (Z i) (by fun_prop) (by fun_prop) (fun x y => ?_) fun x y => ?_
    · have e : mix (Z i) x y = y + ((x - (Z i).starProjection x) - (y - (Z i).starProjection y)) := by unfold mix; abel
      rw [e, _root_.map_add, hB i _ (sub_mem ((Z i).sub_starProjection_mem_orthogonal x)
        ((Z i).sub_starProjection_mem_orthogonal y)), add_zero]
    · congr 3
      refine sum_congr rfl fun k hk => ?_
      have hne : i ≠ k := fun h => hi (h ▸ hk)
      have e : mix (Z i) x y = x + ((Z i).starProjection y - (Z i).starProjection x) := by unfold mix; abel
      rw [e, _root_.map_add, hB k _ ((hZ hne).le (sub_mem ((Z i).starProjection_apply_mem y)
        ((Z i).starProjection_apply_mem x))), add_zero]

end LowerBounds.Reject.Masked.Laplace
