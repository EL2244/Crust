import LowerBounds.Reject.AnyLaw.Proof.PlainPi
/-! # One party at fixed data

A set `A` of what the party may hold gives a density of its response, with or without a weight on its key part. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.One
open MeasureTheory Function Finset Real
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal

variable {U G Ω : Type} [MeasurableSpace U] [MeasurableSpace G] [MeasurableSpace Ω] [AddCommGroup G]

/-- The chance over the coins that the party, in the state `s`, holds a value in `A`. -/
def side (coins : Measure Ω) (A : Set ((U × G) × Ω)) (s : U × G) : ℝ≥0∞ := coins {ω | (s, ω) ∈ A}

/-- The density of the response `z` on the set `A`, with the weight `w` on the key part. -/
def dens (key : Measure U) (coins : Measure Ω) (f : G → ℝ≥0) (v : U → G) (w : G → U → ℝ≥0) (A : Set ((U × G) × Ω))
    (z : G) : ℝ≥0∞ :=
  ∫⁻ u, w z u * (f (z - v u) * side coins A (u, z - v u)) ∂key

variable [MeasurableAdd₂ G] [MeasurableNeg G] {key : Measure U} [IsProbabilityMeasure key] {coins : Measure Ω}
  [IsProbabilityMeasure coins] {f : G → ℝ≥0} {v : U → G} {w : G → U → ℝ≥0} {A : Set ((U × G) × Ω)}

omit [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem measurable_side (hA : MeasurableSet A) : Measurable (side coins A) := measurable_measure_prodMk_left hA

omit [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem side_le (s : U × G) : side coins A s ≤ 1 := prob_le_one

omit [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] [IsProbabilityMeasure coins] in
theorem side_eq (hA : MeasurableSet A) (s : U × G) : side coins A s = ∫⁻ ω, A.indicator 1 (s, ω) ∂coins :=
  (lintegral_indicator_one (measurable_prodMk_left (x := s) hA)).symm

theorem measurable_inner (hf : Measurable f) (hv : Measurable v) (hA : MeasurableSet A) :
    Measurable fun p : G × U => (f (p.1 - v p.2) : ℝ≥0∞) * side coins A (p.2, p.1 - v p.2) := by
  have h : Measurable fun p : G × U => p.1 - v p.2 := measurable_fst.sub (hv.comp measurable_snd)
  exact (hf.comp h).coe_nnreal_ennreal.mul ((measurable_side hA).comp (measurable_snd.prodMk h))

theorem measurable_dens (hf : Measurable f) (hv : Measurable v) (hw : Measurable (uncurry w)) (hA : MeasurableSet A) :
    Measurable (dens key coins f v w A) :=
  (hw.coe_nnreal_ennreal.mul (measurable_inner hf hv hA)).lintegral_prod_right'

/-- The response of a party that holds a value in `A` has the density with no weight. -/
theorem transfer (vol : Measure G) [SigmaFinite vol] [vol.IsAddRightInvariant] (hf : Measurable f) (hv : Measurable v)
    (hA : MeasurableSet A) {g : G → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, A.indicator 1 x * g (x.1.2 + v x.1.1) ∂(key.prod (vol.withDensity fun y => f y)).prod coins =
      ∫⁻ z, dens key coins f v (fun _ _ => 1) A z * g z ∂vol := by
  have hr : Measurable fun s : U × G => g (s.2 + v s.1) := hg.comp (measurable_snd.add (hv.comp measurable_fst))
  have hs := measurable_side (coins := coins) hA
  rw [lintegral_prod _ (by exact ((measurable_one.indicator hA).mul (hr.comp measurable_fst)).aemeasurable)]
  have e1 : ∀ s : U × G, ∫⁻ ω, A.indicator 1 (s, ω) * g (s.2 + v s.1) ∂coins = side coins A s * g (s.2 + v s.1) := fun s => by
    rw [lintegral_mul_const _ (by exact (measurable_one.indicator hA).comp measurable_prodMk_left), side_eq hA]
  simp_rw [e1]
  rw [lintegral_prod _ (by exact (hs.mul hr).aemeasurable)]
  have e2 : ∀ u, ∫⁻ y, side coins A (u, y) * g (y + v u) ∂vol.withDensity (fun y => f y) =
      ∫⁻ z, f (z - v u) * side coins A (u, z - v u) * g z ∂vol := fun u => by
    refine (lintegral_withDensity_eq_lintegral_mul _ hf.coe_nnreal_ennreal
      ((hs.mul hr).comp (measurable_prodMk_left (x := u)))).trans ?_
    rw [← lintegral_sub_right_eq_self _ (v u)]
    refine lintegral_congr fun z => ?_
    simp [mul_assoc]
  simp_rw [e2]
  have hi := measurable_inner (coins := coins) hf hv hA
  rw [lintegral_lintegral_swap (by exact ((hi.mul (hg.comp measurable_fst)).comp measurable_swap).aemeasurable)]
  refine lintegral_congr fun z => ?_
  rw [lintegral_mul_const _ (by exact hi.comp measurable_prodMk_left)]
  simp [dens]

/-- The mean against the weighted mean, at one response, with a factor `c` that does not read the key part. -/
theorem point (h1 : WeightedMean) (hf : Measurable f) (hv : Measurable v) (hA : MeasurableSet A) {δ x : ℝ} (hδ : 0 < δ)
    (hx : 0 < x) (hx1 : x < 1) (z : G) (hw : Weight key δ (w z)) (c S : ℝ≥0) :
    c * (dens key coins f v (fun _ _ => 1) A z - ENNReal.ofReal (1 / (1 - x)) * dens key coins f v w A z) ≤
      ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x) * ∫⁻ u, ENNReal.ofReal
        (hell (f (z - v u) * ((side coins A (u, z - v u)).toReal * c)) S) ∂key := by
  have hi := (measurable_inner (coins := coins) hf hv hA).comp (measurable_prodMk_left (x := z))
  have hz : Measurable fun u => z - v u := measurable_const.sub hv
  let F : U → ℝ≥0 := fun u => f (z - v u) * ((side coins A (u, z - v u)).toNNReal * c)
  have hF : Measurable F :=
    (hf.comp hz).mul ((((measurable_side hA).comp (measurable_id.prodMk hz)).ennreal_toNNReal).mul_const _)
  have eF : ∀ u, (F u : ℝ≥0∞) = c * (f (z - v u) * side coins A (u, z - v u)) := fun u => by
    simp only [F, ENNReal.coe_mul]
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top (side_le _))]
    ring
  have := h1 U key F (w z) S δ x hF hδ hw hx hx1
  simp_rw [eF, mul_left_comm _ (c : ℝ≥0∞)] at this
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top] at this
  rw [ENNReal.mul_sub fun _ _ => ENNReal.coe_ne_top, tsub_le_iff_left, mul_left_comm]
  simpa [dens, F, ENNReal.toReal] using this

omit [IsProbabilityMeasure key] in
/-- The weighted density as one integral over key part and coins. -/
theorem dens_eq (hf : Measurable f) (hv : Measurable v) (hA : MeasurableSet A) (z : G) (hw : Measurable (w z)) :
    dens key coins f v w A z =
      ∫⁻ p, (w z p.1 * f (z - v p.1) : ℝ≥0∞) * A.indicator 1 ((p.1, z - v p.1), p.2) ∂key.prod coins := by
  have hz : Measurable fun u => z - v u := measurable_const.sub hv
  have h1 : Measurable fun u => (w z u * f (z - v u) : ℝ≥0∞) := hw.coe_nnreal_ennreal.mul (hf.comp hz).coe_nnreal_ennreal
  have h2 : Measurable fun p : U × Ω => A.indicator (1 : (U × G) × Ω → ℝ≥0∞) ((p.1, z - v p.1), p.2) :=
    (measurable_one.indicator hA).comp ((measurable_fst.prodMk (hz.comp measurable_fst)).prodMk measurable_snd)
  rw [lintegral_prod _ (by exact ((h1.comp measurable_fst).mul h2).aemeasurable)]
  refine lintegral_congr fun u => ?_
  rw [← mul_assoc]
  rw [side_eq hA]
  exact (lintegral_const_mul _ (h2.comp (measurable_prodMk_left (x := u)))).symm

end LowerBounds.Reject.AnyLaw.One
