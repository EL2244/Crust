import LowerBounds.Reject.Masked.Proof.EarlyPoint
/-! # The first level at fixed data and fixed shifted pieces -/
noncomputable section
namespace LowerBounds.Reject.Masked.Early
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal InnerProductSpace

variable {α : Type} [Fintype α]

theorem tail_pos (K : ℝ) : 0 < tail K := by
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  simpa using gaussianReal_absolutelyContinuous' 0 one_ne_zero h

theorem tail_le_one (K : ℝ) : tail K ≤ 1 := measureReal_le_one

theorem measurable_tail : Measurable tail :=
  Antitone.measurable fun _ _ h => measureReal_mono (Set.Ioi_subset_Ioi h)

theorem measurable_cut (K t : ℝ) : Measurable (cut K t) := by
  unfold cut; exact (measurable_tail.comp (by fun_prop)).div_const _

theorem mix_mix (W : Submodule ℝ (Euc α)) (g y y' : Euc α) : mix W (mix W g y) y' = mix W g y' := by
  simp [mix, Submodule.starProjection_eq_self_iff.2]

theorem inner_mix_in {W : Submodule ℝ (Euc α)} {v : Euc α} (hv : v ∈ W) (g y : Euc α) : ⟪v, mix W g y⟫_ℝ = ⟪v, y⟫_ℝ := by
  have h : ∀ x, ⟪v, W.starProjection x⟫_ℝ = ⟪v, x⟫_ℝ := fun x => by
    rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hv]
  simp [mix, inner_add_right, inner_sub_right, h]

theorem inner_mix_out {W : Submodule ℝ (Euc α)} {v : Euc α} (hv : v ∈ Wᗮ) (g y : Euc α) :
    ⟪v, mix W g y⟫_ℝ = ⟪v, g⟫_ℝ := by
  have h : ∀ x, ⟪v, W.starProjection x⟫_ℝ = 0 := fun x =>
    Submodule.inner_left_of_mem_orthogonal (W.starProjection_apply_mem x) hv
  simp [mix, inner_add_right, inner_sub_right, h]

theorem lintegral_mix (W : Submodule ℝ (Euc α)) {H : Euc α → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ g, ∫⁻ y, H (mix W g y) ∂normal α ∂normal α = ∫⁻ g, H g ∂normal α := by
  rw [← lintegral_prod (fun p : Euc α × Euc α => H (mix W p.1 p.2)) (hH.comp (measurable_mix W)).aemeasurable]
  exact (measurePreserving_fst.comp (preserving_mix W)).lintegral_comp hH

theorem chance_eq {v : Euc α} {θ : ℝ} (hθ : 0 < θ) (hv : ‖v‖ ^ 2 = θ) (t : ℝ) :
    (normal α).real {y | t < ⟪v, y⟫_ℝ} = tail (t / √θ) := by
  have hs : 0 < √θ := sqrt_pos.2 hθ
  have h := map_inner ((√θ)⁻¹ • v)
  rw [norm_smul, mul_pow, hv, norm_inv, Real.norm_of_nonneg hs.le, inv_pow, sq_sqrt hθ.le, inv_mul_cancel₀ hθ.ne',
    Real.toNNReal_one] at h
  rw [tail, ← h, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  congr 1; ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, real_inner_smul_left]
  rw [div_lt_iff₀' hs, mul_inv_cancel_left₀ hs.ne']

/-- The step of the first level for one density `Φ` of the hidden values. -/
theorem fixed {W : Submodule ℝ (Euc α)} {v v' : Euc α} (hv : v ∈ W) (hv' : v' ∈ Wᗮ) {θ K x c : ℝ} (hθ : 0 < θ)
    (hn : ‖v‖ ^ 2 = θ) {Φ : Euc α → ℝ} (hΦ : Measurable Φ) (h0 : ∀ g, 0 ≤ Φ g)
    (fin : ∫⁻ g, ENNReal.ofReal (Φ g) ∂normal α ≠ ∞) (hx : 0 < x) (hx1 : x < 1)
    (hc : ∀ g, √(tail ((K - ⟪v', g⟫_ℝ) / √θ)) + √(1 - tail ((K - ⟪v', g⟫_ℝ) / √θ)) ≤ c * √(tail K)) :
    ∫⁻ g, ENNReal.ofReal (Φ g * cut K (1 - θ) ⟪v', g⟫_ℝ) ∂normal α ≤
      ENNReal.ofReal (1 / (1 - x)) * ∫⁻ g in {g | K < ⟪v + v', g⟫_ℝ}, ENNReal.ofReal (Φ g / tail K) ∂normal α +
        ENNReal.ofReal (c ^ 2 / (2 * x)) *
          ∫⁻ g, ∫⁻ y, ENNReal.ofReal ((√(Φ g) - √(Φ (mix W g y))) ^ 2) ∂normal α ∂normal α := by
  have ht := tail_pos K
  have hS : MeasurableSet {g : Euc α | K < ⟪v + v', g⟫_ℝ} := measurableSet_lt measurable_const (by fun_prop)
  have hmix : ∀ g, Measurable (mix W g) := fun g => (measurable_mix W).comp measurable_prodMk_left
  have m1 : Measurable fun g => ENNReal.ofReal (Φ g * cut K (1 - θ) ⟪v', g⟫_ℝ) :=
    (hΦ.mul ((measurable_cut K _).comp (by fun_prop))).ennreal_ofReal
  have m2 : Measurable ({g : Euc α | K < ⟪v + v', g⟫_ℝ}.indicator fun g => ENNReal.ofReal (Φ g / tail K)) :=
    (hΦ.div_const _).ennreal_ofReal.indicator hS
  have m3 : Measurable fun g => ∫⁻ y, ENNReal.ofReal ((√(Φ g) - √(Φ (mix W g y))) ^ 2) ∂normal α :=
    Measurable.lintegral_prod_right' (f := fun p : Euc α × Euc α => ENNReal.ofReal ((√(Φ p.1) - √(Φ (mix W p.1 p.2))) ^ 2))
      (((hΦ.comp measurable_fst).sqrt.sub (hΦ.comp (measurable_mix W)).sqrt).pow_const 2).ennreal_ofReal
  have avg : ∀ {H : Euc α → ℝ≥0∞}, Measurable H → Measurable fun g => ∫⁻ y, H (mix W g y) ∂normal α := fun hH =>
    Measurable.lintegral_prod_right' (f := fun p : Euc α × Euc α => _) (hH.comp (measurable_mix W))
  rw [← lintegral_indicator hS, ← lintegral_mix W m1, ← lintegral_mix W m2, ← lintegral_mix W m3,
    ← lintegral_const_mul _ (avg m2), ← lintegral_const_mul _ (avg m3), ← lintegral_add_left ((avg m2).const_mul _)]
  have ae := ae_lt_top (avg hΦ.ennreal_ofReal) (by rwa [lintegral_mix W hΦ.ennreal_ofReal])
  refine lintegral_mono_ae (ae.mono fun g hg => ?_)
  have sq : ∀ y, √(Φ (mix W g y)) ^ 2 = Φ (mix W g y) := fun y => sq_sqrt (h0 _)
  have mΨ : Measurable fun y => √(Φ (mix W g y)) := (hΦ.comp (hmix g)).sqrt
  have h2 : MemLp (fun y => √(Φ (mix W g y))) 2 (normal α) := by
    rw [memLp_two_iff_integrable_sq mΨ.aestronglyMeasurable]
    simp_rw [sq]
    exact ⟨(hΦ.comp (hmix g)).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => h0 _)).2 hg⟩
  have hS' : MeasurableSet {y : Euc α | K - ⟪v', g⟫_ℝ < ⟪v, y⟫_ℝ} := measurableSet_lt measurable_const (by fun_prop)
  have key := point (normal α) (fun y => sqrt_nonneg _) h2 hS' hx hx1 (k := c * √(tail K))
    (by rw [chance_eq hθ hn]; exact hc g)
  simp_rw [sq] at key
  rw [chance_eq hθ hn] at key
  have hi : ENNReal.ofReal (tail K)⁻¹ ≠ ∞ := ENNReal.ofReal_ne_top
  have e1 : ∫⁻ y, ENNReal.ofReal (Φ (mix W g y) * cut K (1 - θ) ⟪v', mix W g y⟫_ℝ) ∂normal α =
      ENNReal.ofReal (tail K)⁻¹ * (ENNReal.ofReal (tail ((K - ⟪v', g⟫_ℝ) / √θ)) *
        ∫⁻ y, ENNReal.ofReal (Φ (mix W g y)) ∂normal α) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (tail_pos _).le), inner_mix_out hv', cut, sub_sub_cancel]
    congr 1; ring
  have e2 : ∫⁻ y, {g : Euc α | K < ⟪v + v', g⟫_ℝ}.indicator (fun g => ENNReal.ofReal (Φ g / tail K)) (mix W g y) ∂normal α =
      ENNReal.ofReal (tail K)⁻¹ * ∫⁻ y in {y | K - ⟪v', g⟫_ℝ < ⟪v, y⟫_ℝ}, ENNReal.ofReal (Φ (mix W g y)) ∂normal α := by
    rw [← lintegral_const_mul' _ _ hi, ← lintegral_indicator hS']
    refine lintegral_congr fun y => ?_
    simp only [Set.indicator, Set.mem_ofPred_eq, inner_add_left, inner_mix_in hv, inner_mix_out hv', sub_lt_iff_lt_add]
    split_ifs
    · rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
    · rfl
  simp_rw [mix_mix]
  rw [e1, e2]
  refine (mul_le_mul_right key _).trans_eq ?_
  rw [mul_add, mul_left_comm, ← mul_assoc _ (ENNReal.ofReal (_ / (2 * x))), ← ENNReal.ofReal_mul (by positivity),
    mul_pow, sq_sqrt ht.le]
  congr 3; field_simp

end LowerBounds.Reject.Masked.Early
