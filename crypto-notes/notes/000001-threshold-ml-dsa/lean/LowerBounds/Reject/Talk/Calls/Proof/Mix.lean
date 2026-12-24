import LowerBounds.Reject.Gauss.Proof.Local
/-! # Sums of square roots, and draws mixed from two product draws -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss
open scoped ENNReal NNReal

/-- Minkowski's inequality for countable sums of squares. -/
theorem sqrt_tsum {V : Type*} [Countable V] {F G e : V → ℝ≥0∞}
    (h : ∀ v, F v ^ (1 / 2 : ℝ) ≤ G v ^ (1 / 2 : ℝ) + e v ^ (1 / 2 : ℝ)) :
    (∑' v, F v) ^ (1 / 2 : ℝ) ≤ (∑' v, G v) ^ (1 / 2 : ℝ) + (∑' v, e v) ^ (1 / 2 : ℝ) := by
  let _ : MeasurableSpace V := ⊤
  have hM := ENNReal.lintegral_Lp_add_le (μ := (Measure.count : Measure V)) (p := 2)
    (f := fun v => G v ^ (1 / 2 : ℝ)) (g := fun v => e v ^ (1 / 2 : ℝ)) measurable_from_top.aemeasurable
    measurable_from_top.aemeasurable one_le_two
  simp only [Pi.add_apply, rpow_half_sq, lintegral_count] at hM
  refine le_trans (ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun v => ?_) (by norm_num)) hM
  rw [← rpow_half_sq (F v)]; exact ENNReal.rpow_le_rpow (h v) (by norm_num)

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] (μ : ι → Measure X)
  [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype ι] in
theorem measurable_piecewise (I : Finset ι) : Measurable fun p : (ι → X) × (ι → X) => I.piecewise p.1 p.2 := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i ∈ I
  · simp only [piecewise_eq_of_mem _ _ _ h]; exact (measurable_pi_apply i).comp measurable_fst
  · simp only [piecewise_eq_of_notMem _ _ _ h]; exact (measurable_pi_apply i).comp measurable_snd

/-- Entries in `I` from one draw and the rest from another form a draw from the product. -/
theorem map_piecewise (I : Finset ι) :
    ((Measure.pi μ).prod (Measure.pi μ)).map (fun p => I.piecewise p.1 p.2) = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_piecewise I) (MeasurableSet.univ_pi hs)]
  have h : (fun p : (ι → X) × (ι → X) => I.piecewise p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => if i ∈ I then s i else Set.univ) ×ˢ (Set.univ.pi fun i => if i ∈ I then Set.univ else s i) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod, ← forall_and]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ I <;> simp [h]
  rw [h, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [h]

theorem lintegral_piecewise (I : Finset ι) {f : (ι → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂Measure.pi μ = ∫⁻ y, ∫⁻ x, f (I.piecewise x y) ∂Measure.pi μ ∂Measure.pi μ := by
  conv_lhs => rw [← map_piecewise μ I, lintegral_map hf (measurable_piecewise I)]
  exact lintegral_prod_symm _ (hf.comp (measurable_piecewise I)).aemeasurable

omit [DecidableEq ι] in
theorem lintegral_prod_on (s : Finset ι) {f : ι → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i ∈ s, f i (x i) ∂Measure.pi μ = ∏ i ∈ s, ∫⁻ a, f i a ∂μ i := by
  classical
  have e := lintegral_pi_prod μ (f := fun i a => if i ∈ s then f i a else 1) fun i => by
    split_ifs; exacts [hf i, measurable_const]
  simp only [prod_ite_mem, univ_inter] at e
  rw [e, ← univ_inter s, ← prod_ite_mem, univ_inter]
  refine prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

omit [DecidableEq ι] in
theorem lintegral_prod_sub {I : Finset ι} (s : Finset I) {f : ι → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i ∈ s, f i (x i) ∂Measure.pi μ = ∏ i ∈ s, ∫⁻ a, f i a ∂μ i := by
  simpa only [prod_map, Embedding.coe_subtype] using lintegral_prod_on μ (s.map (Embedding.subtype _)) hf

end LowerBounds.Reject.Talk
