import Pingo.Scores.Proof.Cheaters

/-! # Pingo: the order of choices around the toss is needed

Three controls. A cheater that chooses its direction after the rotation has the largest cosine, and one that chooses `u` after
the shift has the highest shell. A rotation that is chosen after the direction of an honest signer puts its latent on a ray. -/
noncomputable section
namespace Pingo.Scores.Witness
open MeasureTheory ProbabilityTheory Glaze Pingo.Scores.Proof
open Common hiding Vec
open scoped ENNReal RealInnerProductSpace

theorem projLaw_pos_le (n : ℕ) : projLaw n 1 (Set.Ioi 0) ≤ 1 / 2 := by
  haveI := projLaw_prob n 1
  have e : projLaw n 1 (Set.Iio 0) = projLaw n 1 (Set.Ioi 0) := by
    conv_rhs => rw [← projLaw_neg n 1, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    congr 1; ext x; simp
  have s : projLaw n 1 (Set.Ioi 0) + projLaw n 1 (Set.Iio 0) ≤ 1 := by
    have d : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio 0) :=
      Set.disjoint_left.2 fun x a b => lt_asymm (Set.mem_Ioi.1 a) (Set.mem_Iio.1 b)
    rw [← measure_union d measurableSet_Iio]
    exact prob_le_one
  rw [e, ← mul_two] at s
  exact (ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)).2 s

/-- Control: for a unit vector `k`, the unit direction `-O⁻¹ k`, which reads the rotation, has `ω = 1` surely. For a direction that is
fixed before the toss, `ω` is positive with a chance of at most one half. -/
theorem late_direction {T : Type} [MeasurableSpace T] (τ : Measure T) [IsProbabilityMeasure τ]
    (rot : T → Vec 257 ≃ₗᵢ[ℝ] Vec 257) (k : Vec 257) (hk : ‖k‖ = 1) :
    ∃ a : T → Vec 257, (∀ t, ‖a t‖ = 1) ∧ AEMeasurable (fun t => -⟪k, rot t (a t)⟫) τ ∧
      τ.map (fun t => -⟪k, rot t (a t)⟫) = Measure.dirac 1 ∧
      projLaw 256 1 (Set.Ioi 0) < Measure.dirac (1 : ℝ) (Set.Ioi 0) := by
  refine ⟨fun t => (rot t).symm (-k), fun t => by rw [LinearIsometryEquiv.norm_map, norm_neg, hk], ?_, ?_, ?_⟩
  · simp only [LinearIsometryEquiv.apply_symm_apply]; exact aemeasurable_const
  · simp only [LinearIsometryEquiv.apply_symm_apply, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, hk, one_pow,
      Measure.map_const, measure_univ, one_smul]
  · rw [Measure.dirac_apply_of_mem (Set.mem_Ioi.2 one_pos)]
    exact (projLaw_pos_le 256).trans_lt (by norm_num)

/-- Control: the integer `u = -σ`, which reads the shift, names shell 15 surely. Its due chance is `2⁻³²`. -/
theorem late_rank : shift.map (fun σ => shell (rank (-σ) σ)) = pure 15 ∧ shift.map shell 15 = .ofReal (1 / 2 ^ 32) := by
  constructor
  · have : shell 0 = 15 := by decide
    simp only [rank, neg_add_cancel, Int.zero_emod, this]
    exact PMF.map_const _ _
  · rw [map_shell, chance_of_le (l := 15 + 1) le_rfl, sub_zero]
    norm_num [chance, start, ranks]

theorem late_ray (n : ℕ) : ∃ O : Vec (n + 2) → Vec (n + 2) ≃ₗᵢ[ℝ] Vec (n + 2),
    AEMeasurable (fun x : ℝ × Vec (n + 2) => x.1 • O x.2 x.2) ((cutChi (n + 2)).prod (sphereLaw (n + 2))) ∧ ∀ k : ℝ,
    ¬ ((cutChi (n + 2)).prod (sphereLaw (n + 2))).map (fun x => x.1 • O x.2 x.2) ≤ ENNReal.ofReal k • stdGaussian (Vec (n + 2)) := by
  haveI := cutChi_prob (n := n + 2) (by omega); haveI := sphereLaw_prob (n := n + 2) (by omega)
  let e (i : Fin (n + 2)) : Vec (n + 2) := EuclideanSpace.single i 1
  have same : (fun x : ℝ × Vec (n + 2) => x.1 • (ℝ ∙ (x.2 - e 0))ᗮ.reflection x.2) =ᵐ[(cutChi (n + 2)).prod (sphereLaw (n + 2))]
      fun x => x.1 • e 0 := (measurePreserving_snd.quasiMeasurePreserving.ae (sphereLaw_ae_norm (n + 2))).mono fun x hx => by
    simp only []
    rw [Submodule.reflection_sub (by rw [hx]; simp [e])]
  refine ⟨fun a => (ℝ ∙ (a - e 0))ᗮ.reflection, .congr (by fun_prop) same.symm, fun k h => ?_⟩
  have ms : MeasurableSet (innerSL ℝ (e 1) ⁻¹' {0}) := (innerSL ℝ (e 1)).continuous.measurable (measurableSet_singleton 0)
  have zero : stdGaussian (Vec (n + 2)) (innerSL ℝ (e 1) ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton 0), IsGaussian.map_eq_gaussianReal,
      variance_dual_stdGaussian, innerSL_apply_norm]
    haveI := noAtoms_gaussianReal (μ := ∫ x, innerSL ℝ (e 1) x ∂stdGaussian (Vec (n + 2))) (v := (‖e 1‖ ^ 2).toNNReal) (by simp [e])
    exact measure_singleton 0
  have a := h (innerSL ℝ (e 1) ⁻¹' {0})
  rw [Measure.map_congr same, Measure.map_apply (by fun_prop) ms, Measure.smul_apply, zero, smul_zero,
    Set.eq_univ_of_forall (s := _ ⁻¹' _) fun x => by simp [e, inner_smul_right, EuclideanSpace.inner_single_left],
    measure_univ] at a
  exact one_ne_zero (le_zero_iff.1 a)

/-- Control: let the rotation read the direction. Then no factor bounds the latent by the standard normal distribution. -/
theorem late_rotation : ∃ O : Vec 257 → Vec 257 ≃ₗᵢ[ℝ] Vec 257,
    AEMeasurable (fun x : ℝ × Vec 257 => x.1 • O x.2 x.2) ((cutChi 257).prod (sphereLaw 257)) ∧ ∀ k : ℝ,
    ¬ ((cutChi 257).prod (sphereLaw 257)).map (fun x => x.1 • O x.2 x.2) ≤ ENNReal.ofReal k • stdGaussian (Vec 257) :=
  late_ray 255

end Pingo.Scores.Witness
