import LowerBounds.Reject.Masked.Proof.Defs
import LowerBounds.Reject.Masked.Proof.GapKernel
import LowerBounds.Reject.Masked.Proof.GapDense
/-! # The gap of resampling along subspaces

The claim is an inequality between continuous quadratic forms on square integrable functions. On combinations of
exponentials it is the positivity of a kernel, and these combinations are dense. -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal InnerProductSpace

namespace Gap
variable {α : Type} [Fintype α]

theorem preserving_first : MeasurePreserving Prod.fst ((normal α).prod (normal α)) (normal α) := measurePreserving_fst

theorem preserving_mixed (U : Submodule ℝ (Euc α)) :
    MeasurePreserving (fun p : Euc α × Euc α => mix U p.1 p.2) ((normal α).prod (normal α)) (normal α) :=
  preserving_first.comp (preserving_mix U)

/-- A function read at the first of two vectors. -/
def atFirst : Lp ℝ 2 (normal α) →ₗᵢ[ℝ] Lp ℝ 2 ((normal α).prod (normal α)) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ preserving_first

/-- A function read after its part in `U` is resampled. -/
def atMix (U : Submodule ℝ (Euc α)) : Lp ℝ 2 (normal α) →ₗᵢ[ℝ] Lp ℝ 2 ((normal α).prod (normal α)) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (preserving_mixed U)

theorem atFirst_toLp {f : Euc α → ℝ} (hf : MemLp f 2 (normal α)) :
    atFirst hf.toLp =ᵐ[(normal α).prod (normal α)] fun p => f p.1 :=
  (Lp.coeFn_compMeasurePreserving _ preserving_first).trans
    (preserving_first.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)

theorem atMix_toLp (U : Submodule ℝ (Euc α)) {f : Euc α → ℝ} (hf : MemLp f 2 (normal α)) :
    atMix U hf.toLp =ᵐ[(normal α).prod (normal α)] fun p => f (mix U p.1 p.2) :=
  (Lp.coeFn_compMeasurePreserving _ (preserving_mixed U)).trans
    ((preserving_mixed U).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)

theorem inner_exp (a b : Euc α) :
    ⟪expLp a, expLp b⟫_ℝ = exp (‖a‖ ^ 2 / 2) * exp (‖b‖ ^ 2 / 2) * exp ⟪a, b⟫_ℝ := by
  rw [← exp_add, ← exp_add, show ‖a‖ ^ 2 / 2 + ‖b‖ ^ 2 / 2 + ⟪a, b⟫_ℝ = ‖a + b‖ ^ 2 / 2 by rw [norm_add_sq_real]; ring,
    ← integral_exp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_exp a).coeFn_toLp, (memLp_exp b).coeFn_toLp] with x ha hb
  simp only [expLp, ha, hb, RCLike.inner_apply, conj_trivial, inner_add_left, exp_add, mul_comm]

theorem inner_cross (U : Submodule ℝ (Euc α)) (a b : Euc α) : ⟪atFirst (expLp a), atMix U (expLp b)⟫_ℝ =
    exp (‖a‖ ^ 2 / 2) * exp (‖b‖ ^ 2 / 2) * exp ⟪Uᗮ.starProjection a, Uᗮ.starProjection b⟫_ℝ := by
  have e : ‖a‖ ^ 2 / 2 + ‖b‖ ^ 2 / 2 + ⟪Uᗮ.starProjection a, Uᗮ.starProjection b⟫_ℝ =
      ‖a + Uᗮ.starProjection b‖ ^ 2 / 2 + ‖U.starProjection b‖ ^ 2 / 2 := by
    rw [norm_add_sq_real, inner_proj, U.norm_sq_eq_add_norm_sq_starProjection b]; ring
  rw [← exp_add, ← exp_add, e, exp_add, ← integral_exp, ← integral_exp, ← integral_prod_mul, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [atFirst_toLp (memLp_exp a), atMix_toLp U (memLp_exp b)] with p ha hb
  simp only [expLp, ha, hb, RCLike.inner_apply, conj_trivial, mix, ← exp_add, ← Submodule.starProjection_orthogonal_val,
    inner_add_left, inner_add_right, Submodule.inner_starProjection_left_eq_right]
  congr 1; ring

/-- What resampling in `U` changes. -/
def diff (U : Submodule ℝ (Euc α)) : Lp ℝ 2 (normal α) →L[ℝ] Lp ℝ 2 ((normal α).prod (normal α)) :=
  atFirst.toContinuousLinearMap - (atMix U).toContinuousLinearMap

theorem diff_apply (U : Submodule ℝ (Euc α)) (F : Lp ℝ 2 (normal α)) : diff U F = atFirst F - atMix U F := rfl

theorem inner_diff (U : Submodule ℝ (Euc α)) (a b : Euc α) : ⟪diff U (expLp a), diff U (expLp b)⟫_ℝ =
    2 * (exp (‖a‖ ^ 2 / 2) * exp (‖b‖ ^ 2 / 2) * (exp ⟪a, b⟫_ℝ - exp ⟪Uᗮ.starProjection a, Uᗮ.starProjection b⟫_ℝ)) := by
  rw [diff_apply, diff_apply, inner_sub_left, inner_sub_right, inner_sub_right, LinearIsometry.inner_map_map,
    LinearIsometry.inner_map_map, real_inner_comm (atFirst (expLp b)), inner_cross, inner_cross, inner_exp,
    real_inner_comm (Uᗮ.starProjection a)]
  ring

theorem norm_diff_sum {ι : Type} [Fintype ι] (U : Submodule ℝ (Euc α)) (a : ι → Euc α) (c : ι → ℝ) :
    ‖diff U (∑ i, c i • expLp (a i))‖ ^ 2 = 2 * ∑ i, ∑ j, c i * exp (‖a i‖ ^ 2 / 2) * (c j * exp (‖a j‖ ^ 2 / 2)) *
      (exp ⟪a i, a j⟫_ℝ - exp (seen Uᗮ a i j)) := by
  rw [← real_inner_self_eq_norm_sq, map_sum, sum_inner, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, inner_diff, seen]
  ring

theorem gap_Lp {T : ℕ} {U : Fin T → Submodule ℝ (Euc α)} {W : Submodule ℝ (Euc α)} {lam : ℝ} (hU : ∀ h, U h ≤ W)
    (hf : ∀ x, lam * ‖W.starProjection x‖ ^ 2 ≤ ∑ h, ‖(U h).starProjection x‖ ^ 2) (F : Lp ℝ 2 (normal α)) :
    lam * ‖diff W F‖ ^ 2 ≤ ∑ h, ‖diff (U h) F‖ ^ 2 := by
  refine closure_minimal (t := {F | lam * ‖diff W F‖ ^ 2 ≤ ∑ h, ‖diff (U h) F‖ ^ 2}) (fun G hG => ?_)
    (isClosed_le (by fun_prop) (by fun_prop)) (dense_exp F)
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 hG
  choose a ha using fun i => (g i).2
  simp only [Set.mem_ofPred_eq, ← ha, norm_diff_sum, ← mul_sum]
  have := (pos_kernel hU hf a).2 fun i => c i * exp (‖a i‖ ^ 2 / 2)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (sub_nonneg.1 (this.trans_eq ?_)) zero_le_two
  rw [sum_comm (s := (univ : Finset (Fin T))), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset (Fin T))), mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [← mul_sum]; ring

theorem lintegral_diff (U : Submodule ℝ (Euc α)) {f : Euc α → ℝ} (hm : Measurable f) (hf : MemLp f 2 (normal α)) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f x - f (mix U x y)) ^ 2) ∂normal α ∂normal α = ENNReal.ofReal (‖diff U hf.toLp‖ ^ 2) := by
  have hc : diff U hf.toLp =ᵐ[(normal α).prod (normal α)] fun p => f p.1 - f (mix U p.1 p.2) :=
    (Lp.coeFn_sub _ _).trans ((atFirst_toLp hf).sub (atMix_toLp U hf))
  have hm' : Measurable fun p : Euc α × Euc α => ENNReal.ofReal ((f p.1 - f (mix U p.1 p.2)) ^ 2) :=
    (((hm.comp measurable_fst).sub (hm.comp (measurable_mix U))).pow_const 2).ennreal_ofReal
  rw [← lintegral_prod _ hm'.aemeasurable, ← real_inner_self_eq_norm_sq, L2.inner_def,
    ofReal_integral_eq_lintegral_ofReal (L2.integrable_inner _ _) (ae_of_all _ fun _ => real_inner_self_nonneg)]
  refine lintegral_congr_ae ?_
  filter_upwards [hc] with p hp
  simp only [hp, RCLike.inner_apply, conj_trivial, sq]

end Gap

theorem sweepGap_holds : SweepGap := by
  intro α _ T U W lam f h0 hU hw hm hf
  simp only [Gap.lintegral_diff _ hm hf]
  rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact ENNReal.ofReal_le_ofReal (Gap.gap_Lp hU hw _)

end LowerBounds.Reject.Masked
