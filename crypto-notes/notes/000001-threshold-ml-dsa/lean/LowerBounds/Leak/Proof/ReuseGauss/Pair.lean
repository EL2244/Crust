import LowerBounds.Leak.Proof.ReuseGauss.Density
/-! The accepted pair: its density against the two accepted responses, what it shows of the key, and its distribution
under Gaussian rejection. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Leak.Gauss
open Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal

section Any
variable {Y : Type} [AddCommGroup Y] [MeasurableSpace Y]

theorem IsTest.finite {α : Type} [MeasurableSpace α] (p : Measure α) [IsFiniteMeasure p] {a : α → ℝ≥0∞}
    (ha : ∀ y, a y ≤ 1) : IsFiniteMeasure (p.withDensity a) :=
  isFiniteMeasure_withDensity (ne_top_of_le_ne_top (by simp) (lintegral_mono ha))

theorem once_finite (p : Measure Y) [IsFiniteMeasure p] {a : Y → ℝ≥0∞} (ha : IsTest a) (u : Y) :
    IsFiniteMeasure (once p a u) := by
  have := IsTest.finite p ha.2
  unfold once
  infer_instance

theorem measurable_both {a₁ a₂ : Y → ℝ≥0∞} (h₁ : Measurable a₁) (h₂ : Measurable a₂) :
    Measurable fun y : Y × Y => a₁ y.1 * a₂ y.2 :=
  (h₁.comp measurable_fst).mul (h₂.comp measurable_snd)

theorem measurable_shift [MeasurableAdd Y] (u₁ u₂ : Y) : Measurable fun y : Y × Y => (y.1 + u₁, y.2 + u₂) :=
  (measurable_fst.add_const u₁).prodMk (measurable_snd.add_const u₂)

end Any

theorem pair_holds : Pair := by
  intro Y _ _ _ p _ Λ a₁ a₂ u₁ u₂ hΛ h₁ h₂ hp
  have := IsTest.finite p.fst h₁.2
  have := IsTest.finite p.snd h₂.2
  have hA := measurable_both h₁.1 h₂.1
  have hg : Measurable fun z : Y × Y => Λ (z.1 - u₁, z.2 - u₂) := by
    simp only [sub_eq_add_neg]
    exact hΛ.comp (measurable_shift _ _)
  have e1 : (p.withDensity fun y => a₁ y.1 * a₂ y.2) =
      ((p.fst.withDensity a₁).prod (p.snd.withDensity a₂)).withDensity Λ := by
    conv_lhs => rw [hp]
    rw [prod_withDensity h₁.1 h₂.1, ← withDensity_mul _ hΛ hA, ← withDensity_mul _ hA hΛ, mul_comm]
  have e2 := map_withDensity ((p.fst.withDensity a₁).prod (p.snd.withDensity a₂)) (measurable_shift u₁ u₂) hg
  simp only [add_sub_cancel_right] at e2
  rw [twice, e1, once, once, Measure.map_prod_map _ _ (measurable_add_const u₁) (measurable_add_const u₂)]
  exact e2

/-- Two weights that agree on the preimage of a set give the same image there. -/
theorem restrict_congr {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (p : Measure α) {a a' : α → ℝ≥0∞}
    {T : α → β} (hT : Measurable T) {R : Set β} (hR : MeasurableSet R) (h : ∀ y, T y ∈ R → a y = a' y) :
    ((p.withDensity a).map T).restrict R = ((p.withDensity a').map T).restrict R := by
  rw [Measure.restrict_map hT hR, Measure.restrict_map hT hR, restrict_withDensity (hT hR), restrict_withDensity (hT hR),
    withDensity_congr_ae ((ae_restrict_iff' (hT hR)).2 (Filter.Eventually.of_forall h))]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem join_zero : join ((0, 0) : (ι → ℝ) × (ι → ℝ)) = 0 := by
  funext i; cases i <;> rfl

theorem nonces_density {K : Matrix ι ι ℝ} (hK : Contracts K) : ∃ c : ℝ, 0 < c ∧
    (nonces K = volume.withDensity fun z => ENNReal.ofReal (c * dens (cov K) (join z))) ∧ ∀ m : (ι → ℝ) × (ι → ℝ),
      gaussPair K m.1 m.2 = volume.withDensity fun z => ENNReal.ofReal (c * dens (cov K) (join z - join m)) := by
  obtain ⟨c, hc, h⟩ := gaussPair_eq hK
  exact ⟨c, hc, by simpa [join_zero, nonces] using h (0, 0), h⟩

/-- The ratio of the joint distribution of the nonces to the product of the marginals. -/
def ratio (K : Matrix ι ι ℝ) (c : ℝ) (z : (ι → ℝ) × (ι → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (c * exp (-(join z ⬝ᵥ gap K *ᵥ join z) / 2))

theorem measurable_ratio (K : Matrix ι ι ℝ) (c : ℝ) : Measurable (ratio K c) :=
  ((measurable_exp.comp ((measurable_dot measurable_join
    ((measurable_mulVec _).comp measurable_join)).neg.div_const 2)).const_mul c).ennreal_ofReal

theorem nonces_ratio {K : Matrix ι ι ℝ} (hK : Contracts K) :
    ∃ c : ℝ, 0 < c ∧ nonces K = ((nonces K).fst.prod (nonces K).snd).withDensity (ratio K c) := by
  obtain ⟨c, hc, h, -⟩ := nonces_density hK
  obtain ⟨c₁, hc₁, h₁⟩ := normal_eq (μ := ι)
  refine ⟨c / c₁ ^ 2, by positivity, ?_⟩
  have hf : Measurable fun x : ι → ℝ => ENNReal.ofReal (c₁ * rho x) := (measurable_rho.const_mul c₁).ennreal_ofReal
  rw [nonces_fst hK, nonces_snd hK, h, h₁, prod_withDensity hf hf,
    ← withDensity_mul _ (measurable_both hf hf) (measurable_ratio _ _)]
  refine congrArg _ (funext fun z => ?_)
  have h2 : exp (-(join z ⬝ᵥ (cov K)⁻¹ *ᵥ join z) / 2) =
      exp (-(z.1 ⬝ᵥ z.1) / 2) * exp (-(z.2 ⬝ᵥ z.2) / 2) * exp (-(join z ⬝ᵥ gap K *ᵥ join z) / 2) := by
    rw [← exp_add, ← exp_add, gap_quad, join_dot]
    congr 1
    ring
  simp only [Pi.mul_apply, ratio, dens, rho]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), h2]
  congr 1
  field_simp

theorem once_normal_ac (a : (ι → ℝ) → ℝ≥0∞) (ha : Measurable a) (u : ι → ℝ) : once (normal ι) a u ≪ volume := by
  obtain ⟨c, -, h⟩ := normal_eq (μ := ι)
  have hf : Measurable fun x : ι → ℝ => ENNReal.ofReal (c * rho x) := (measurable_rho.const_mul c).ennreal_ofReal
  rw [once, h, ← withDensity_mul _ hf ha, map_shift _ (hf.mul ha)]
  exact withDensity_absolutelyContinuous _ _

theorem shows_holds : Shows := by
  intro ι κ _ _ _ K C₁ C₂ a₁ a₂ s s' r first second both hK t₁ t₂ e₁ e₂ n₁ n₂ hb
  obtain ⟨c, hc, hΛ⟩ := nonces_ratio hK
  have hp (k : κ → ℝ) : both k = ((first k).prod (second k)).withDensity fun z => ratio K c (z.1 - C₁ *ᵥ k, z.2 - C₂ *ᵥ k) :=
    pair_holds _ _ _ _ _ _ _ (measurable_ratio K c) (t₁ k) (t₂ k) hΛ
  have hm (k : κ → ℝ) : Measurable fun z : (ι → ℝ) × (ι → ℝ) => ratio K c (z.1 - C₁ *ᵥ k, z.2 - C₂ *ᵥ k) :=
    (measurable_ratio K c).comp ((measurable_fst.sub_const _).prodMk (measurable_snd.sub_const _))
  have : IsFiniteMeasure (first s) := once_finite _ (t₁ s) _
  have : IsFiniteMeasure (second s) := once_finite _ (t₂ s) _
  rw [hp, hp, ← e₁, ← e₂, ← withDensity_smul _ (hm s'),
    withDensity_eq_iff_of_sigmaFinite (hm s).aemeasurable ((hm s').const_smul r).aemeasurable] at hb
  have hν : NeZero ((first s).prod (second s)) := ⟨fun h => by
    have h1 := congrArg (· (Set.univ ×ˢ Set.univ)) h
    simp only [Measure.prod_prod, Measure.coe_zero, Pi.zero_apply, mul_eq_zero, Measure.measure_univ_eq_zero] at h1
    exact h1.elim n₁ n₂⟩
  have hac : (first s).prod (second s) ≪ volume := by
    refine Measure.AbsolutelyContinuous.prod ?_ ?_
    · simpa only [first, nonces_fst hK] using once_normal_ac _ (t₁ s).1 _
    · simpa only [second, nonces_snd hK] using once_normal_ac _ (t₂ s).1 _
  set u := join (C₁ *ᵥ s, C₂ *ᵥ s) with hu
  set u' := join (C₁ *ᵥ s', C₂ *ᵥ s') with hu'
  have hw : join (C₁ *ᵥ (s - s'), C₂ *ᵥ (s - s')) = u - u' := by
    rw [mulVec_sub, mulVec_sub]
    exact join_sub (C₁ *ᵥ s, C₂ *ᵥ s) (C₁ *ᵥ s', C₂ *ᵥ s')
  refine hidden_of_gap hK (C₁ *ᵥ (s - s'), C₂ *ᵥ (s - s')) ?_
  rw [hw]
  by_contra hne
  have hnull := hac ((volume_measurePreserving_sumPiEquivProdPi_symm fun _ : ι ⊕ ι => ℝ).quasiMeasurePreserving.preimage_null
    (null_level _ hne (log r.toReal + (u ⬝ᵥ gap K *ᵥ u - u' ⬝ᵥ gap K *ᵥ u') / 2)))
  obtain ⟨z, hz, hz'⟩ := (hb.and (measure_eq_zero_iff_ae_notMem.1 hnull)).exists
  apply hz'
  show join z ⬝ᵥ gap K *ᵥ (u - u') = _
  have h1 := congrArg ENNReal.toReal hz
  simp only [ratio, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, join_sub z (C₁ *ᵥ s, C₂ *ᵥ s),
    join_sub z (C₁ *ᵥ s', C₂ *ᵥ s'), ← hu, ← hu'] at h1
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), mul_left_comm,
    mul_right_inj' hc.ne'] at h1
  have hr : r.toReal ≠ 0 := fun h => by
    rw [h, zero_mul] at h1
    exact (exp_pos _).ne' h1
  have h2 := congrArg log h1
  rw [log_mul hr (exp_pos _).ne', log_exp, log_exp, quad_sub (gap_transpose K), quad_sub (gap_transpose K)] at h2
  rw [mulVec_sub, dotProduct_sub]
  linarith

/-! ## Gaussian rejection -/

/-- The test with no clipping. -/
def tilt (M : ℝ) (u y : ι → ℝ) : ℝ≥0∞ := ENNReal.ofReal (rho (y + u) / (M * rho y))

theorem measurable_tilt (M : ℝ) (u : ι → ℝ) : Measurable (tilt M u) :=
  ((measurable_rho.comp (measurable_add_const u)).div (measurable_rho.const_mul M)).ennreal_ofReal

theorem gaussTest_isTest (M : ℝ) (u : ι → ℝ) : IsTest (gaussTest M u) :=
  ⟨measurable_const.min (measurable_tilt M u), fun _ => min_le_left _ _⟩

theorem gaussTest_le (M : ℝ) (u y : ι → ℝ) : gaussTest M u y ≤ tilt M u y := min_le_right _ _

theorem gaussTest_eq {M : ℝ} (hM : 0 < M) {u y : ι → ℝ} (h : y + u ∈ unclipped M u) : gaussTest M u y = tilt M u y := by
  refine min_eq_right (ENNReal.ofReal_le_one.2 ((div_le_one (mul_pos hM (rho_pos y))).2 ?_))
  simpa [unclipped] using h

theorem measurableSet_unclipped (M : ℝ) (u : ι → ℝ) : MeasurableSet (unclipped M u) :=
  measurableSet_le measurable_rho ((measurable_rho.comp (measurable_sub_const u)).const_mul M)

theorem once_tilt {M : ℝ} (hM : 0 < M) (u : ι → ℝ) : once (normal ι) (tilt M u) u = ENNReal.ofReal (1 / M) • normal ι := by
  obtain ⟨c, hc, h⟩ := normal_eq (μ := ι)
  have hf : Measurable fun x : ι → ℝ => ENNReal.ofReal (c * rho x) := (measurable_rho.const_mul c).ennreal_ofReal
  rw [once, h, ← withDensity_mul _ hf (measurable_tilt M u), map_shift _ (hf.mul (measurable_tilt M u)),
    ← withDensity_smul _ hf]
  refine congrArg _ (funext fun z => ?_)
  have := rho_pos (z - u)
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, tilt, sub_add_cancel]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem alone_holds : Alone := by
  intro ι _ _ K u M hK hM p hp
  obtain rfl : p = normal ι := by rcases hp with h | h <;> simp [h, nonces_fst hK, nonces_snd hK]
  rw [← once_tilt hM]
  exact restrict_congr _ (measurable_add_const u) (measurableSet_unclipped M u) fun y => gaussTest_eq hM

instance : (volume : Measure ((ι → ℝ) × (ι → ℝ))).IsAddRightInvariant :=
  inferInstanceAs ((volume : Measure (ι → ℝ)).prod volume).IsAddRightInvariant

theorem twice_tilt {K : Matrix ι ι ℝ} (hK : Contracts K) {M₁ M₂ : ℝ} (h₁ : 0 < M₁) (h₂ : 0 < M₂) (u₁ u₂ : ι → ℝ) :
    twice (nonces K) (tilt M₁ u₁) (tilt M₂ u₂) u₁ u₂ =
      ENNReal.ofReal (exp (u₁ ⬝ᵥ K *ᵥ u₂) / (M₁ * M₂)) • gaussPair K (-(K *ᵥ u₂)) (-(Kᵀ *ᵥ u₁)) := by
  obtain ⟨c, hc, h, hm⟩ := nonces_density hK
  have hf (m : ι ⊕ ι → ℝ) : Measurable fun z : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal (c * dens (cov K) (join z - m)) :=
    (((measurable_dens _).comp (measurable_join.sub_const _)).const_mul c).ennreal_ofReal
  have hf0 : Measurable fun z : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal (c * dens (cov K) (join z)) := by
    simpa using hf 0
  have hA := measurable_both (measurable_tilt M₁ u₁) (measurable_tilt M₂ u₂)
  rw [twice, h, hm (-(K *ᵥ u₂), -(Kᵀ *ᵥ u₁)), ← withDensity_mul _ hf0 hA, ← withDensity_smul _ (hf _)]
  refine (map_shift volume (hf0.mul hA) (u₁, u₂)).trans (congrArg _ (funext fun z => ?_))
  have e := tilt_exponent hK z (u₁, u₂)
  have e0 : join (z - (u₁, u₂)) = join z - join (u₁, u₂) := join_sub z (u₁, u₂)
  have e1 := join_dot (z - (u₁, u₂)) (z - (u₁, u₂))
  have e2 := join_dot z z
  rw [e0] at e1
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, tilt, dens, rho, e0, Prod.fst_sub, Prod.snd_sub,
    sub_add_cancel] at e1 ⊢
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e3 : exp (-((join z - join (u₁, u₂)) ⬝ᵥ (cov K)⁻¹ *ᵥ (join z - join (u₁, u₂))) / 2) * exp (-(z.1 ⬝ᵥ z.1) / 2) *
      exp (-(z.2 ⬝ᵥ z.2) / 2) = exp (u₁ ⬝ᵥ K *ᵥ u₂) *
      exp (-((join z - join (-(K *ᵥ u₂), -(Kᵀ *ᵥ u₁))) ⬝ᵥ (cov K)⁻¹ *ᵥ (join z - join (-(K *ᵥ u₂), -(Kᵀ *ᵥ u₁)))) / 2) *
      exp (-((z.1 - u₁) ⬝ᵥ (z.1 - u₁)) / 2) * exp (-((z.2 - u₂) ⬝ᵥ (z.2 - u₂)) / 2) := by
    simp only [← exp_add]
    congr 1
    simp only at e
    linarith
  field_simp
  simp only [neg_div] at e3
  linear_combination e3

theorem law_holds : Law := by
  intro ι _ _ K u₁ u₂ M₁ M₂ both ideal R hK h₁ h₂
  simp only [ideal, ← twice_tilt hK h₁ h₂]
  refine ⟨restrict_congr _ (measurable_shift u₁ u₂) ((measurableSet_unclipped _ _).prod (measurableSet_unclipped _ _))
    fun y hy => by rw [gaussTest_eq h₁ hy.1, gaussTest_eq h₂ hy.2], ?_⟩
  exact Measure.map_mono (withDensity_mono (Filter.Eventually.of_forall fun y =>
    mul_le_mul' (gaussTest_le _ _ _) (gaussTest_le _ _ _))) (measurable_shift u₁ u₂)

end LowerBounds.Leak.Gauss
