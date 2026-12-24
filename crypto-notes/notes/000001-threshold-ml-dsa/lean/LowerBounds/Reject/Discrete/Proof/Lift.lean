import LowerBounds.Reject.Discrete.Proof.Theta
import LowerBounds.Reject.Gauss.Proof.Point
/-! # Vectors of discrete Gaussians, and the step at one response with a key drawn in two steps -/
noncomputable section
namespace LowerBounds.Reject.Discrete
open MeasureTheory ProbabilityTheory Real Common Common.Gauss Gauss
open scoped ENNReal NNReal

variable {ι : Type} [Fintype ι]

theorem lintegral_pi_prod {X : Type*} [MeasurableSpace X] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    {f : ι → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ (fun i (x : ι → X) => f i (x i))
    (iIndepFun_pi fun i => (hf i).aemeasurable) fun i => (hf i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ => (measurePreserving_eval μ i).lintegral_comp (hf i)

theorem lintegral_toMeasure (p : PMF ℤ) (f : ℤ → ℝ≥0∞) : ∫⁻ x, f x ∂p.toMeasure = mean p f := by
  rw [lintegral_countable', mean]
  exact tsum_congr fun x => by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), mul_comm]

/-- Independent discrete Gaussians with widths `s` and centres `c`. -/
def gvec (s c : ι → ℝ) : Measure (ι → ℤ) := Measure.pi fun i => (gauss (s i) (c i)).toMeasure

instance (s c : ι → ℝ) : IsProbabilityMeasure (gvec s c) := by unfold gvec; infer_instance

theorem gvec_singleton (s c : ι → ℝ) (u : ι → ℤ) : gvec s c {u} = ∏ i, gauss (s i) (c i) (u i) := by
  rw [gvec, ← Set.univ_pi_singleton, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

theorem lintegral_gvec_prod (s c : ι → ℝ) (f : ι → ℤ → ℝ≥0∞) :
    ∫⁻ u, ∏ i, f i (u i) ∂gvec s c = ∏ i, mean (gauss (s i) (c i)) (f i) := by
  rw [gvec, lintegral_pi_prod _ fun i => measurable_of_countable _]
  simp_rw [lintegral_toMeasure]

theorem measurable_gauss {σ : ℝ} (hσ : σ ≠ 0) (u : ℤ) : Measurable fun c => gauss σ c u := by
  simp_rw [← ofReal_dpm hσ]; exact (measurable_dpm σ u).ennreal_ofReal

theorem measurable_gvec_singleton {σ : ℝ} (hσ : σ ≠ 0) (u : ι → ℤ) :
    Measurable fun c : ι → ℝ => gvec (fun _ => σ) c {u} := by
  simp_rw [gvec_singleton]
  exact Finset.measurable_prod _ fun i _ => (measurable_gauss hσ (u i)).comp (measurable_pi_apply i)

theorem measurable_lintegral_gvec {σ : ℝ} (hσ : σ ≠ 0) (f : (ι → ℤ) → ℝ≥0∞) :
    Measurable fun c : ι → ℝ => ∫⁻ u, f u ∂gvec (fun _ => σ) c := by
  simp_rw [lintegral_countable']
  exact Measurable.tsum fun u => (measurable_gvec_singleton hσ u).const_mul _

/-- The two-step draw exceeds the true key distribution by at most the factor `blur`. -/
theorem two_step_vec {σ : ℝ} {ρ : ι → ℝ} (hσ : 1 / 2 ≤ σ) (hρ : ∀ i, 0 < ρ i) (h : ∀ i, 2 * σ ^ 2 ≤ ρ i ^ 2)
    (f : (ι → ℤ) → ℝ≥0∞) :
    ∫⁻ c, ∫⁻ u, f u ∂gvec (fun _ => σ) c ∂(Measure.pi fun i => gaussianReal 0 (ρ i ^ 2 - σ ^ 2).toNNReal) ≤
      .ofReal (blur (Fintype.card ι) σ) * ∫⁻ u, f u ∂gvec ρ 0 := by
  have hs : σ ≠ 0 := (show 0 < σ by linarith).ne'
  simp_rw [lintegral_countable' (μ := gvec _ _)]
  rw [lintegral_tsum fun u => ((measurable_gvec_singleton hs u).const_mul _).aemeasurable, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [lintegral_const_mul _ (measurable_gvec_singleton hs u), mul_left_comm]
  refine mul_le_mul_right ?_ _
  simp_rw [gvec_singleton]
  rw [lintegral_pi_prod _ (f := fun i c => gauss σ c (u i)) fun i => measurable_gauss hs (u i)]
  refine (Finset.prod_le_prod' fun i _ => two_step hσ (hρ i) (h i) (u i)).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, blur,
    Finset.card_univ]
  congr 3; ring

/-- The exponential of a linear form, under integers drawn near the centres `c`. -/
theorem mgf_gvec {σ : ℝ} (hσ : 1 / 2 ≤ σ) (c t : ι → ℝ) :
    ∫⁻ u, .ofReal (exp (∑ i, t i * u i)) ∂gvec (fun _ => σ) c ≤
      .ofReal (exp (∑ i, t i * c i + (∑ i, t i ^ 2 * σ ^ 2) / 2 + 13 * ripple σ * σ ^ 2 * ∑ i, |t i|)) := by
  simp_rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  rw [lintegral_gvec_prod _ _ fun i x => .ofReal (exp (t i * x))]
  refine (Finset.prod_le_prod' fun i _ => mgf_centre hσ (c i) (t i)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]

/-- Minkowski's inequality keeps a triangle inequality between square roots under averaging. -/
theorem root_mix {X : Type*} [MeasurableSpace X] (μ : Measure X) {a b c : X → ℝ≥0∞} (hb : Measurable b)
    (hc : Measurable c) (h : ∀ x, a x ^ (1 / 2 : ℝ) ≤ b x ^ (1 / 2 : ℝ) + c x ^ (1 / 2 : ℝ)) :
    (∫⁻ x, a x ∂μ) ^ (1 / 2 : ℝ) ≤ (∫⁻ x, b x ∂μ) ^ (1 / 2 : ℝ) + (∫⁻ x, c x ∂μ) ^ (1 / 2 : ℝ) := by
  have hM := ENNReal.lintegral_Lp_add_le (μ := μ) (p := 2) (f := fun x => b x ^ (1 / 2 : ℝ))
    (g := fun x => c x ^ (1 / 2 : ℝ)) (by fun_prop) (by fun_prop) one_le_two
  simp only [Pi.add_apply, rpow_half_sq] at hM
  refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)) hM
  rw [← rpow_half_sq (a x)]; exact ENNReal.rpow_le_rpow (h x) (by norm_num)

theorem root_tsum {X : Type} [Countable X] {a b c : X → ℝ≥0∞} (k : X → ℝ≥0∞)
    (h : ∀ x, a x ^ (1 / 2 : ℝ) ≤ b x ^ (1 / 2 : ℝ) + c x ^ (1 / 2 : ℝ)) :
    (∑' x, a x * k x) ^ (1 / 2 : ℝ) ≤ (∑' x, b x * k x) ^ (1 / 2 : ℝ) + (∑' x, c x * k x) ^ (1 / 2 : ℝ) := by
  let _ : MeasurableSpace X := ⊤
  have := root_mix (Measure.count) (a := fun x => a x * k x) (b := fun x => b x * k x) (c := fun x => c x * k x)
    measurable_from_top measurable_from_top fun x => by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / 2 by norm_num), ← add_mul]
      exact mul_le_mul_left (h x) _
  simpa only [lintegral_count] using this

/-- The step at one response, with the weight on the centre of a key drawn in two steps. -/
theorem point_lift {U C : Type*} [MeasurableSpace U] [DiscreteMeasurableSpace U] [MeasurableSpace C] (P : Measure U)
    [IsProbabilityMeasure P] (γ : Measure C) (k : C → Measure U) [∀ c, IsProbabilityMeasure (k c)]
    (hk : ∀ f : U → ℝ≥0∞, Measurable fun c => ∫⁻ u, f u ∂k c) {F e : U → ℝ≥0∞} {W : C → ℝ≥0∞} (hW : Measurable W)
    (G : ℝ≥0∞) {r b η : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (hη : 0 < η) (hW1 : ∫⁻ c, W c ∂γ = 1)
    (hW2 : ∫⁻ c, W c ^ 2 ∂γ ≤ .ofReal r) (hdom : ∫⁻ c, ∫⁻ u, e u ∂k c ∂γ ≤ .ofReal b * ∫⁻ u, e u ∂P)
    (h1 : ∀ u, F u ^ (1 / 2 : ℝ) ≤ G ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ))
    (h2 : ∀ u, G ^ (1 / 2 : ℝ) ≤ F u ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ)) :
    ∫⁻ u, F u ∂P ≤ .ofReal (1 + η) * (∫⁻ c, W c * ∫⁻ u, F u ^ (1 / 2 : ℝ) ∂k c ∂γ) ^ (2 : ℝ) +
      .ofReal ((1 + 1 / η) * (1 + √(r * b)) ^ 2) * ∫⁻ u, e u ∂P := by
  set A := ∫⁻ c, W c * ∫⁻ u, F u ^ (1 / 2 : ℝ) ∂k c ∂γ
  set E := (∫⁻ u, e u ∂P) ^ (1 / 2 : ℝ) with hE
  have hS := sqrt_nonneg (r * b)
  have hold : ∫⁻ c, W c * (∫⁻ u, e u ∂k c) ^ (1 / 2 : ℝ) ∂γ ≤ .ofReal √(r * b) * E := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq γ (p := 2) (q := 2) Real.HolderConjugate.two_two
      (f := W) (g := fun c => (∫⁻ u, e u ∂k c) ^ (1 / 2 : ℝ)) hW.aemeasurable ((hk e).pow_const _).aemeasurable
    simp only [Pi.mul_apply, rpow_half_sq, ENNReal.rpow_two (W _)] at this
    refine this.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hW2 (by norm_num))
      (ENNReal.rpow_le_rpow hdom (by norm_num))).trans (le_of_eq ?_))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.ofReal_mul hr, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hr hb) (by norm_num), sqrt_eq_rpow]
  have hc : ∀ c, G ^ (1 / 2 : ℝ) ≤ ∫⁻ u, F u ^ (1 / 2 : ℝ) ∂k c + (∫⁻ u, e u ∂k c) ^ (1 / 2 : ℝ) := fun c => by
    have jen := ENNReal.lintegral_mul_norm_pow_le (μ := k c) (f := e) Measurable.of_discrete.aemeasurable
      (g := fun _ => 1) aemeasurable_const (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at jen
    calc G ^ (1 / 2 : ℝ) = ∫⁻ _, G ^ (1 / 2 : ℝ) ∂k c := by simp
      _ ≤ ∫⁻ u, F u ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ) ∂k c := lintegral_mono h2
      _ ≤ _ := by rw [lintegral_add_left Measurable.of_discrete]; exact add_le_add_right jen _
  have hG : G ^ (1 / 2 : ℝ) ≤ A + .ofReal √(r * b) * E := by
    calc G ^ (1 / 2 : ℝ) = ∫⁻ c, W c * G ^ (1 / 2 : ℝ) ∂γ := by rw [lintegral_mul_const _ hW, hW1, one_mul]
      _ ≤ ∫⁻ c, W c * ∫⁻ u, F u ^ (1 / 2 : ℝ) ∂k c + W c * (∫⁻ u, e u ∂k c) ^ (1 / 2 : ℝ) ∂γ :=
        lintegral_mono fun c => by rw [← mul_add]; exact mul_le_mul_right (hc c) _
      _ = A + _ := lintegral_add_left (hW.mul (hk _)) _
      _ ≤ _ := add_le_add_right hold _
  have hM := root_mix P (a := F) (b := fun _ => G) (c := e) measurable_const Measurable.of_discrete h1
  simp only [lintegral_const, measure_univ, mul_one] at hM
  have hroot : (∫⁻ u, F u ∂P) ^ (1 / 2 : ℝ) ≤ A + .ofReal (1 + √(r * b)) * E := by
    calc _ ≤ G ^ (1 / 2 : ℝ) + E := hM
      _ ≤ A + .ofReal √(r * b) * E + E := add_le_add_left hG _
      _ = _ := by rw [ENNReal.ofReal_add zero_le_one hS, ENNReal.ofReal_one]; ring
  rw [← rpow_half_sq (∫⁻ u, F u ∂P)]
  refine (ENNReal.rpow_le_rpow hroot (by norm_num)).trans ((add_sq_le_eta hη _ _).trans (le_of_eq ?_))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hE, rpow_half_sq, ENNReal.rpow_two (ENNReal.ofReal (1 + _)),
    ← ENNReal.ofReal_pow (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end LowerBounds.Reject.Discrete
