import Glaze.Proof.Polar

/-! # Glaze, lemma 2: the uniform law on the sphere, and the forced latent -/
noncomputable section
namespace Glaze
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

section
variable {n : ℕ} (hn : 0 < n)
include hn

lemma nontrivial_vec : Nontrivial (Vec n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  infer_instance

/-- The normalizing integrals of the two laws are finite and positive. -/
lemma polar_norms : (volume : Measure (Vec n)).toSphere Set.univ ≠ 0 ∧ (volume : Measure (Vec n)).toSphere Set.univ ≠ ⊤ ∧
    (∫⁻ r in Set.Ioi 0, ENNReal.ofReal (chiDensity n r)) ≠ 0 ∧ (∫⁻ r in Set.Ioi 0, ENNReal.ofReal (chiDensity n r)) ≠ ⊤ := by
  have := nontrivial_vec hn
  set T := (volume : Measure (Vec n)).toSphere Set.univ
  set I := ∫⁻ r in Set.Ioi 0, ENNReal.ofReal (chiDensity n r)
  have hT0 : T ≠ 0 := by
    simp only [T, Ne, Measure.measure_univ_eq_zero]; exact Measure.toSphere_ne_zero _
  have hTtop : T ≠ ⊤ := measure_ne_top _ _
  have hK : ∫⁻ u : Metric.sphere (0 : Vec n) 1, ∫⁻ r in Set.Ioi 0, polarKer n Set.univ u r ∂volume
      ∂(volume : Measure (Vec n)).toSphere = I * T := by
    simp only [polarKer, Set.indicator_univ, one_mul]
    rw [lintegral_const]
  have hcIT : ENNReal.ofReal (gaussC n) * (I * T) = 1 := by
    rw [← hK, ← stdGaussian_polar hn MeasurableSet.univ, measure_univ]
  refine ⟨hT0, hTtop, fun h => ?_, fun h => ?_⟩
  · rw [h, zero_mul, mul_zero] at hcIT; exact zero_ne_one hcIT
  · rw [h, ENNReal.top_mul hT0, ENNReal.mul_top (by simpa using gaussC_pos n)] at hcIT
    exact ENNReal.top_ne_one hcIT

lemma chiLaw_prob : IsProbabilityMeasure (chiLaw n) := by
  obtain ⟨-, -, hI0, hItop⟩ := polar_norms hn
  constructor
  rw [chiLaw, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel hI0 hItop]

lemma sphereLaw_prob : IsProbabilityMeasure (sphereLaw n) := by
  obtain ⟨hT0, hTtop, -, -⟩ := polar_norms hn
  constructor
  rw [sphereLaw, Measure.smul_apply, Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel hT0 hTtop]

omit hn in
/-- The uniform law on the sphere lies on the unit sphere. -/
lemma sphereLaw_ae_norm (n : ℕ) : ∀ᵐ u ∂sphereLaw n, ‖u‖ = 1 := by
  rw [sphereLaw]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff measurable_subtype_coe.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
  exact Filter.Eventually.of_forall fun u => norm_eq_of_mem_sphere u

/-- The uniform law on the sphere is the law of the direction `G/‖G‖` of a standard normal vector. -/
lemma sphereLaw_eq_map : sphereLaw n = (stdGaussian (Vec n)).map fun x => ‖x‖⁻¹ • x := by
  have := chiLaw_prob hn
  have := sphereLaw_prob hn
  rw [← polar n hn, Measure.map_map (by fun_prop) (by fun_prop)]
  have hae : (fun x : Vec n => ‖x‖⁻¹ • x) ∘ (fun p : ℝ × Vec n => p.1 • p.2) =ᵐ[(chiLaw n).prod (sphereLaw n)] Prod.snd := by
    have h1 : ∀ᵐ r ∂chiLaw n, 0 < r := by
      rw [chiLaw]
      refine (Measure.ae_smul_measure ?_ _)
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
    have h2 : ∀ᵐ u ∂sphereLaw n, ‖u‖ = 1 := sphereLaw_ae_norm n
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae h2] with p hp1 hp2
    simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hp2, mul_one, smul_smul,
      inv_mul_cancel₀ hp1.ne', one_smul]
  rw [Measure.map_congr hae, Measure.map_snd_prod, measure_univ, one_smul]

end

theorem sphereInvariant : SphereInvariant := by
  intro n L
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (volume : Measure (Vec 0)).toSphere = 0 := by
      rw [Measure.toSphere_eq_zero_iff_finrank]; simp
    simp [sphereLaw, h0]
  · rw [sphereLaw_eq_map hn, Measure.map_map L.continuous.measurable (by fun_prop)]
    have e : (L ∘ fun x : Vec n => ‖x‖⁻¹ • x) = (fun x => ‖x‖⁻¹ • x) ∘ L := by
      funext x; simp [map_smul]
    rw [e, ← Measure.map_map (by fun_prop) L.continuous.measurable, stdGaussian_map]

theorem latentForced : LatentForced := by
  intro n T _ τ _ rot hn hrot
  have := chiLaw_prob hn
  have := sphereLaw_prob hn
  have hF : Measurable fun p : T × (ℝ × Vec n) => (p.1, p.2.1 • rot p.1 p.2.2) := by
    refine measurable_fst.prodMk ?_
    exact measurable_snd.fst.smul (hrot.comp (measurable_fst.prodMk measurable_snd.snd))
  ext S hS
  rw [Measure.map_apply hF hS, Measure.prod_apply (hF hS), Measure.prod_apply hS]
  refine lintegral_congr fun t => ?_
  have hrt : Measurable (rot t) := (rot t).continuous.measurable
  have hsec : MeasurableSet {y : Vec n | (t, y) ∈ S} := measurable_prodMk_left hS
  show ((chiLaw n).prod (sphereLaw n)) {p | (t, p.1 • rot t p.2) ∈ S} = stdGaussian (Vec n) {y | (t, y) ∈ S}
  have e : {p : ℝ × Vec n | (t, p.1 • rot t p.2) ∈ S} =
      (fun p : ℝ × Vec n => p.1 • p.2) ⁻¹' ((rot t) ⁻¹' {y | (t, y) ∈ S}) := by
    ext p; simp [map_smul]
  rw [e, ← Measure.map_apply (by fun_prop) (hrt hsec), polar n hn, ← Measure.map_apply hrt hsec, stdGaussian_map]

end Glaze
