import LowerBounds.Reject.AnyLaw.Statement
/-! # Tools for examples on countable groups -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Witness
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal

/-- The value `b` with chance `η`, and `a` otherwise. -/
def coin {U : Type} [MeasurableSpace U] (a b : U) (η : ℝ≥0) : Measure U :=
  ((1 - η : ℝ≥0) : ℝ≥0∞) • Measure.dirac a + (η : ℝ≥0∞) • Measure.dirac b

theorem prob_coin {U : Type} [MeasurableSpace U] (a b : U) {η : ℝ≥0} (h : η ≤ 1) : IsProbabilityMeasure (coin a b η) :=
  ⟨by simp only [coin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.coe_add, tsub_add_cancel_of_le h, ENNReal.coe_one]⟩

theorem coin_left {U : Type} [MeasurableSpace U] [MeasurableSingletonClass U] {a b : U} (h : a ≠ b) (η : ℝ≥0) :
    coin a b η {a} = (1 - η : ℝ≥0) := by
  simp [coin, h.symm]

theorem coin_right {U : Type} [MeasurableSpace U] [MeasurableSingletonClass U] {a b : U} (h : a ≠ b) (η : ℝ≥0) :
    coin a b η {b} = η := by
  simp [coin, h]

/-- A point of chance `δ` or more bounds the envelope by its value. -/
theorem envelope_le {U : Type} [MeasurableSpace U] [MeasurableSingletonClass U] (μ : Measure U) [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) (F : U → ℝ≥0) (u₀ : U) (h : ENNReal.ofReal δ ≤ μ {u₀}) : envelope μ δ F ≤ F u₀ := by
  classical
  have h0 : μ {u₀} ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hδ) h).ne'
  have ht : μ {u₀} ≠ ∞ := measure_ne_top _ _
  set c : ℝ≥0 := (μ {u₀}).toNNReal with hc
  have hcc : (c : ℝ≥0∞) = μ {u₀} := ENNReal.coe_toNNReal ht
  have hc0 : c ≠ 0 := by intro e; rw [e] at hcc; exact h0 hcc.symm
  have hδc : δ ≤ c := by
    rw [← hcc] at h
    exact (ENNReal.ofReal_le_coe).1 h
  have key : ∀ g : U → ℝ≥0∞, ∫⁻ u, ((({u₀} : Set U).indicator (fun _ => c⁻¹) u : ℝ≥0) : ℝ≥0∞) * g u ∂μ = g u₀ := fun g => by
    have e : (fun u => ((({u₀} : Set U).indicator (fun _ => c⁻¹) u : ℝ≥0) : ℝ≥0∞) * g u) =
        ({u₀} : Set U).indicator fun _ => (c⁻¹ : ℝ≥0) * g u₀ := by
      ext u
      by_cases hu : u = u₀
      · subst hu; simp
      · simp [hu]
    rw [e, lintegral_indicator_const (measurableSet_singleton _), ← hcc, mul_right_comm, ← ENNReal.coe_mul,
      inv_mul_cancel₀ hc0, ENNReal.coe_one, one_mul]
  refine iInf₂_le_of_le (({u₀} : Set U).indicator fun _ => c⁻¹)
    ⟨measurable_const.indicator (measurableSet_singleton _), fun u => ?_, by simpa using key fun _ => 1⟩ (key _).le
  by_cases hu : u = u₀
  · subst hu
    simpa using inv_anti₀ hδ hδc
  · simp [hu, hδ.le]

/-- If the least value has chance `δ` or more, it is the envelope. -/
theorem envelope_eq {U : Type} [MeasurableSpace U] [MeasurableSingletonClass U] (μ : Measure U) [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) (F : U → ℝ≥0) (u₀ : U) (h : ENNReal.ofReal δ ≤ μ {u₀}) (hmin : ∀ u, F u₀ ≤ F u) :
    envelope μ δ F = F u₀ := by
  refine (envelope_le μ hδ F u₀ h).antisymm (le_iInf₂ fun w hw => ?_)
  calc (F u₀ : ℝ≥0∞) = ∫⁻ u, w u * F u₀ ∂μ := by rw [lintegral_mul_const _ hw.1.coe_nnreal_ennreal, hw.2.2, one_mul]
    _ ≤ _ := lintegral_mono fun u => mul_le_mul_right (ENNReal.coe_le_coe.2 (hmin u)) _

variable {T : ℕ} {D U G : Type} [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]

theorem prob_state {P : Parties T D U G} (h : P.Ok) (j : Fin T) (d : D) : IsProbabilityMeasure (P.stateDist j d) := by
  have := h.2.2.1 j
  have : IsProbabilityMeasure (P.pieceDist j d) :=
    ⟨by rw [Parties.pieceDist, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, (h.2.2.2.1 j).2]⟩
  unfold Parties.stateDist; infer_instance

theorem play_honest {M : Test T D U G} (h : M.toParties.Ok) (d : D) :
    M.playDist (fun _ _ => univ) d = Measure.pi fun i => M.stateDist i d := by
  unfold Test.playDist
  congr 1; ext1 i
  have := prob_state h i d
  exact cond_univ _

/-- On a countable group with counting measure, the chance of a response is the mean of the shifted density. -/
theorem law_response [Countable G] [MeasurableSingletonClass G] [Countable U] [MeasurableSingletonClass U]
    {P : Parties T D U G} (h : P.Ok) (hv : P.vol = Measure.count) (j : Fin T) (d : D) (z : G) :
    (P.stateDist j d).map (P.response d) {z} = ∫⁻ u, P.piece j d (z - P.shift d u) ∂P.key j := by
  have : IsProbabilityMeasure (P.pieceDist j d) :=
    ⟨by rw [Parties.pieceDist, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, (h.2.2.2.1 j).2]⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), Parties.stateDist,
    Measure.prod_apply (Set.to_countable _).measurableSet]
  refine lintegral_congr fun u => ?_
  have e : Prod.mk u ⁻¹' (P.response d ⁻¹' {z}) = {z - P.shift d u} := by
    ext y; simp [Parties.response, eq_sub_iff_add_eq]
  rw [e, Parties.pieceDist, withDensity_apply _ (measurableSet_singleton _), hv, lintegral_singleton,
    Measure.count_singleton, mul_one]

theorem hell_self (a : ℝ) : hell a a = 0 := by simp [hell]

theorem hell_zero {a : ℝ} (ha : 0 ≤ a) : hell a 0 = a := by simp [hell, sq_sqrt ha]

theorem hell_le_one {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) : hell a b ≤ 1 := by
  have h1 := sqrt_le_one.2 ha
  have h2 := sqrt_le_one.2 hb
  have h3 := sqrt_nonneg a
  have h4 := sqrt_nonneg b
  unfold hell; nlinarith

end LowerBounds.Reject.AnyLaw.Witness
