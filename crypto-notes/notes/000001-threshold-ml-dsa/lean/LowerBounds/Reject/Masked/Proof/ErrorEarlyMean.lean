import LowerBounds.Reject.Masked.Proof.Tens
import LowerBounds.Reject.Checked.Proof.Variance
/-! # Resampling moves a function by at most twice its distance to one that ignores the resampled part -/
noncomputable section
namespace LowerBounds.Reject.Masked.ErrorEarly
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal InnerProductSpace

/-- Two independent draws lie apart by twice the variance. -/
theorem apart_le {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {a : X → ℝ} (ha : Measurable a)
    {C : ℝ} (hb : ∀ x, |a x| ≤ C) (c : ℝ) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((a x - a y) ^ 2) ∂μ ∂μ ≤ 2 * ∫⁻ x, ENNReal.ofReal ((a x - c) ^ 2) ∂μ := by
  have int : ∀ c : ℝ, Integrable (fun x => (a x - c) ^ 2) μ := fun c =>
    Checked.integrable_bdd μ ((ha.sub_const c).pow_const 2) (C := (C + |c|) ^ 2) fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left (hb x) _)) 2
  have lin : ∀ c : ℝ, ∫⁻ x, ENNReal.ofReal ((a x - c) ^ 2) ∂μ =
      ENNReal.ofReal (∫ x, a x ^ 2 ∂μ - (∫ x, a x ∂μ) ^ 2 + (∫ x, a x ∂μ - c) ^ 2) := fun c => by
    rw [← Checked.sq_split μ ha hb c, ofReal_integral_eq_lintegral_ofReal (int c) (ae_of_all _ fun _ => sq_nonneg _)]
  have hV : 0 ≤ ∫ x, a x ^ 2 ∂μ - (∫ x, a x ∂μ) ^ 2 := by
    have h1 := Checked.sq_split μ ha hb (∫ x, a x ∂μ)
    have h2 : 0 ≤ ∫ x, (a x - ∫ x, a x ∂μ) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    rw [h1] at h2; simpa using h2
  have e : ∀ x, ∫⁻ y, ENNReal.ofReal ((a x - a y) ^ 2) ∂μ =
      ENNReal.ofReal (∫ x, a x ^ 2 ∂μ - (∫ x, a x ∂μ) ^ 2) + ENNReal.ofReal ((a x - ∫ x, a x ∂μ) ^ 2) := fun x => by
    simp_rw [sub_sq_comm (a x)]
    rw [lin, ENNReal.ofReal_add hV (sq_nonneg _)]
  simp_rw [e]
  rw [lintegral_add_left measurable_const, lin, lin, lintegral_const, measure_univ, mul_one, sub_self, two_mul]
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_) <;> nlinarith [sq_nonneg (∫ x, a x ∂μ - c)]

variable {α : Type} [Fintype α]

theorem mix_mix (U : Submodule ℝ (Euc α)) (g y y' : Euc α) : mix U (mix U g y) y' = mix U g y' := by
  have e : ∀ x, U.starProjection (U.starProjection x) = U.starProjection x := fun x =>
    Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem x)
  simp only [mix, _root_.map_add, map_sub, e]
  abel

theorem mix_sub_mem (U : Submodule ℝ (Euc α)) (g y : Euc α) : mix U g y - g ∈ U := by
  have : mix U g y - g = U.starProjection y - U.starProjection g := by rw [mix]; abel
  rw [this]
  exact U.sub_mem (U.starProjection_apply_mem y) (U.starProjection_apply_mem g)

theorem lintegral_mix (U : Submodule ℝ (Euc α)) {f : Euc α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂normal α = ∫⁻ g, ∫⁻ y, f (mix U g y) ∂normal α ∂normal α := by
  rw [← (measurePreserving_fst.comp (preserving_mix U)).lintegral_comp hf]
  exact lintegral_prod (fun p : Euc α × Euc α => f (mix U p.1 p.2)) (hf.comp (measurable_mix U)).aemeasurable

theorem resample_one (U : Submodule ℝ (Euc α)) {a c : Euc α → ℝ} (ha : Measurable a) (hc : Measurable c) {C : ℝ}
    (hb : ∀ g, |a g| ≤ C) (hi : ∀ g y, c (mix U g y) = c g) :
    ∫⁻ g, ∫⁻ y, ENNReal.ofReal ((a g - a (mix U g y)) ^ 2) ∂normal α ∂normal α ≤
      2 * ∫⁻ g, ENNReal.ofReal ((a g - c g) ^ 2) ∂normal α := by
  have h1 : Measurable fun g => ∫⁻ y, ENNReal.ofReal ((a g - a (mix U g y)) ^ 2) ∂normal α :=
    Measurable.lintegral_prod_right' (f := fun p : Euc α × Euc α => ENNReal.ofReal ((a p.1 - a (mix U p.1 p.2)) ^ 2))
      (((ha.comp measurable_fst).sub (ha.comp (measurable_mix U))).pow_const 2).ennreal_ofReal
  rw [lintegral_mix U h1, lintegral_mix U (f := fun g => ENNReal.ofReal ((a g - c g) ^ 2))
    ((ha.sub hc).pow_const 2).ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun g => ?_
  simp only [mix_mix, hi]
  exact apart_le (normal α) (ha.comp ((measurable_mix U).comp measurable_prodMk_left)) (fun y => hb _) (c g)

/-- The same under a further integral. -/
theorem resample {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν] (U : Submodule ℝ (Euc α))
    {a c : Ω → Euc α → ℝ} (ha : Measurable fun p : Ω × Euc α => a p.1 p.2) (hc : Measurable fun p : Ω × Euc α => c p.1 p.2)
    {C : ℝ} (hb : ∀ ω g, |a ω g| ≤ C) (hi : ∀ ω g y, c ω (mix U g y) = c ω g) :
    ∫⁻ g, ∫⁻ y, ∫⁻ ω, ENNReal.ofReal ((a ω g - a ω (mix U g y)) ^ 2) ∂ν ∂normal α ∂normal α ≤
      2 * ∫⁻ ω, ∫⁻ g, ENNReal.ofReal ((a ω g - c ω g) ^ 2) ∂normal α ∂ν := by
  have hm : Measurable fun q : (Euc α × Euc α) × Ω => ENNReal.ofReal ((a q.2 q.1.1 - a q.2 (mix U q.1.1 q.1.2)) ^ 2) :=
    (((ha.comp (measurable_snd.prodMk measurable_fst.fst)).sub
      (ha.comp (measurable_snd.prodMk ((measurable_mix U).comp measurable_fst)))).pow_const 2).ennreal_ofReal
  rw [← lintegral_prod (fun p : Euc α × Euc α => ∫⁻ ω, ENNReal.ofReal ((a ω p.1 - a ω (mix U p.1 p.2)) ^ 2) ∂ν)
    hm.lintegral_prod_right'.aemeasurable, lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [lintegral_prod (fun p : Euc α × Euc α => ENNReal.ofReal ((a ω p.1 - a ω (mix U p.1 p.2)) ^ 2))
    (hm.comp measurable_prodMk_right).aemeasurable]
  exact resample_one U (ha.comp measurable_prodMk_left) (hc.comp measurable_prodMk_left) (hb ω) (hi ω)

/-- A gap of the Gram matrix bounds the projections on the lines from below. -/
theorem frame_le {T : ℕ} (ψ : Fin T → Euc α) {lam : ℝ} (hl : 0 < lam)
    (hg : ∀ c : Fin T → ℝ, lam * ∑ h, c h ^ 2 * ‖ψ h‖ ^ 2 ≤ ‖∑ h, c h • ψ h‖ ^ 2) (v : Euc α) :
    lam * ‖(Submodule.span ℝ (Set.range ψ)).starProjection v‖ ^ 2 ≤ ∑ h, ‖(ℝ ∙ ψ h).starProjection v‖ ^ 2 := by
  set W := Submodule.span ℝ (Set.range ψ)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (W.starProjection_apply_mem v)
  have h1 : ‖W.starProjection v‖ ^ 2 = ⟪W.starProjection v, v⟫_ℝ := by
    have := W.starProjection_inner_eq_zero v _ (W.starProjection_apply_mem v)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at this
    linarith
  have h2 : ∀ h, c h * ⟪ψ h, v⟫_ℝ ≤ (|c h| * ‖ψ h‖) * ‖(ℝ ∙ ψ h).starProjection v‖ := fun h => by
    have := (ℝ ∙ ψ h).starProjection_inner_eq_zero v _ (Submodule.mem_span_singleton_self _)
    rw [inner_sub_left, sub_eq_zero, real_inner_comm] at this
    rw [this, mul_assoc, real_inner_comm]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)))
  have h3 : ‖W.starProjection v‖ ^ 2 ≤ ∑ h, (|c h| * ‖ψ h‖) * ‖(ℝ ∙ ψ h).starProjection v‖ := by
    rw [h1, ← hc, sum_inner]
    exact sum_le_sum fun h _ => by rw [real_inner_smul_left]; exact h2 h
  have h4 := sum_mul_sq_le_sq_mul_sq univ (fun h => |c h| * ‖ψ h‖) fun h => ‖(ℝ ∙ ψ h).starProjection v‖
  simp only [mul_pow, sq_abs] at h4
  have h5 := hg c
  rw [hc] at h5
  have hS : 0 ≤ ∑ h, ‖(ℝ ∙ ψ h).starProjection v‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  set N := ‖W.starProjection v‖ ^ 2
  have hN : 0 ≤ N := sq_nonneg _
  rcases hN.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact hS
  have h6 : N ^ 2 ≤ (∑ h, c h ^ 2 * ‖ψ h‖ ^ 2) * ∑ h, ‖(ℝ ∙ ψ h).starProjection v‖ ^ 2 :=
    (pow_le_pow_left₀ hN h3 2).trans h4
  refine le_of_mul_le_mul_left ?_ h0
  nlinarith [mul_le_mul_of_nonneg_right h5 hS, mul_le_mul_of_nonneg_left h6 hl.le]

end LowerBounds.Reject.Masked.ErrorEarly
