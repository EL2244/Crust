import LowerBounds.Reject.Rests.Proof.ShareMoments
import LowerBounds.Reject.Rests.Proof.AnovaRows
/-! # A linear form in the shifted pieces has a small mean on passes -/
noncomputable section
namespace LowerBounds.Reject.Rests.Share
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.ErrorLate
open scoped ENNReal NNReal InnerProductSpace

variable {T : ℕ} {σ : Type} [Fintype σ]

theorem shift_eq {a : Euc (Fin T × σ) → ℝ≥0} (ha : Measurable a) (δ : Euc (Fin T × σ)) {k : Euc (Fin T × σ) → ℝ≥0∞}
    (hk : Measurable k) : ∫⁻ y, a y * k (y + δ) ∂normal _ =
      ∫⁻ z, ENNReal.ofReal (a (z - δ) * exp (⟪δ, z⟫_ℝ - ‖δ‖ ^ 2 / 2)) * k z ∂normal _ := by
  have := lintegral_shift δ (F := fun z => a (z - δ) * k z)
    ((ha.comp (measurable_id.sub_const δ)).coe_nnreal_ennreal.mul hk)
  simp only [add_sub_cancel_right] at this
  rw [this]
  exact lintegral_congr fun z => by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ← mul_assoc, mul_comm (ENNReal.ofReal _)]

/-- At fixed hidden values. -/
theorem score_at {a : Euc (Fin T × σ) → ℝ≥0} (ha : Measurable a) (h1 : ∀ y, a y ≤ 1) (δ c : Euc (Fin T × σ)) :
    ‖∫ y, a y * ⟪c, y + δ⟫_ℝ ∂normal _‖ₑ ≤ (∫⁻ y, ‖⟪c, y + δ⟫_ℝ‖ₑ ^ 2 ∂normal _) ^ (1 / 2 : ℝ) ∧
    ‖∫ y, a y * ⟪c, y + δ⟫_ℝ ∂normal _‖ₑ ≤
      ((∑ h, moved (rows σ {h}) fun z => √(a (z - δ) * exp (⟪δ, z⟫_ℝ - ‖δ‖ ^ 2 / 2))) / 2) ^ (1 / 2 : ℝ) *
        ((∫⁻ y, ‖⟪c, y + δ⟫_ℝ‖ₑ ^ 2 ∂normal _) ^ (1 / 2 : ℝ) + (∫⁻ y, ‖⟪c, y⟫_ℝ‖ₑ ^ 2 ∂normal _) ^ (1 / 2 : ℝ)) := by
  have drop : ∀ y (t : ℝ≥0∞), a y * t ≤ t := fun y t => mul_le_of_le_one_left' (ENNReal.coe_le_one_iff.2 (h1 y))
  have ml : Measurable fun y => ⟪c, y + δ⟫_ℝ := by fun_prop
  have mc : Measurable fun y => ⟪c, y⟫_ℝ := by fun_prop
  constructor
  · refine (enorm_integral_le_lintegral_enorm _).trans (le_trans (lintegral_mono fun y => ?_)
      ((schwarz (normal _) (g := fun _ => 1) ml.enorm.aemeasurable aemeasurable_const).trans (by simp)))
    rw [enorm_mul, NNReal.enorm_eq, mul_one]
    exact drop _ _
  set Φ : Euc (Fin T × σ) → ℝ := fun z => a (z - δ) * exp (⟪δ, z⟫_ℝ - ‖δ‖ ^ 2 / 2) with hΦ
  have mΦ : Measurable Φ := (ha.comp (measurable_id.sub_const δ)).coe_nnreal_real.mul (by fun_prop)
  have Φ0 : ∀ z, 0 ≤ Φ z := fun z => by positivity
  have sq : ∀ z, ‖√(Φ z)‖ₑ ^ 2 = ENNReal.ofReal (Φ z) := fun z => by rw [enorm_sq, sq_sqrt (Φ0 z)]
  have mass : ∫⁻ z, ENNReal.ofReal (Φ z) ∂normal _ ≤ 1 := by
    have := shift_eq ha δ (k := fun _ => 1) measurable_const
    simp only [mul_one] at this
    exact this.symm.trans_le ((lintegral_mono (g := fun _ => 1) fun y => ENNReal.coe_le_one_iff.2 (h1 y)).trans (by simp))
  have h2 : MemLp (fun z => √(Φ z)) 2 (normal _) := memLp_of_sq mΦ.sqrt (by
    simp only [sq_sqrt (Φ0 _)]; exact ne_top_of_le_ne_top ENNReal.one_ne_top mass)
  have e : ∫ y, a y * ⟪c, y + δ⟫_ℝ ∂normal _ = ∫ z, √(Φ z) ^ 2 * ⟪c, z⟫_ℝ ∂normal _ := by
    refine transfer _ _ ha.coe_nnreal_real (mΦ.sqrt.pow_const 2) ml mc (fun _ => NNReal.coe_nonneg _) (fun _ => sq_nonneg _)
      fun k hk => ?_
    simp only [sq_sqrt (Φ0 _), ENNReal.ofReal_coe_nnreal]
    exact shift_eq ha δ (k := fun z => k ⟪c, z⟫_ℝ) (hk.comp mc)
  have h3 : MemLp (fun z => √(Φ z) - ∫ y, √(Φ y) ∂normal _) 2 (normal _) := h2.sub (memLp_const _)
  rw [e]
  refine (one (normal _) mΦ.sqrt mc (line c).1 (line c).2 (∫ y, √(Φ y) ∂normal _) (by
    simp only [enorm_sq]; rw [lintegral_sq h3]; exact ENNReal.ofReal_ne_top)).trans (mul_le_mul' ?_ (add_le_add ?_ ?_)) <;>
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  · simp only [enorm_sq]
    rw [ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_comm]
    exact var_le_moved mΦ.sqrt h2
  · simp only [sq]
    exact (shift_eq ha δ (k := fun z => ‖⟪c, z⟫_ℝ‖ₑ ^ 2) (mc.enorm.pow_const 2)).symm.trans_le (lintegral_mono fun y => drop _ _)
  · simp only [sq]
    exact mul_le_of_le_one_left' mass

theorem score {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {a : Ω → Euc (Fin T × σ) → ℝ≥0}
    (ha : Measurable fun p : Ω × Euc (Fin T × σ) => a p.1 p.2) (h1 : ∀ ω y, a ω y ≤ 1) {δ c : Ω → Euc (Fin T × σ)}
    (hδ : Measurable δ) (hc : Measurable c) {good : Set Ω} (hg : MeasurableSet good) {ζ e b : ℝ} (he : 0 ≤ e) (hb : 0 ≤ b)
    (hζ : ν goodᶜ ≤ ENNReal.ofReal ζ)
    (hE : ∫⁻ ω, good.indicator (fun ω => ∑ h, moved (rows σ {h})
      fun z => √(a ω (z - δ ω) * exp (⟪δ ω, z⟫_ℝ - ‖δ ω‖ ^ 2 / 2))) ω ∂ν ≤ ENNReal.ofReal (2 * e ^ 2))
    (hX : ∫⁻ ω, ∫⁻ y, ‖⟪c ω, y + δ ω⟫_ℝ‖ₑ ^ 2 ∂normal _ ∂ν ≤ ENNReal.ofReal (b ^ 2))
    (hZ : ∫⁻ ω, ∫⁻ y, ‖⟪c ω, y⟫_ℝ‖ₑ ^ 2 ∂normal _ ∂ν ≤ ENNReal.ofReal (b ^ 2)) :
    |∫ p, a p.1 p.2 * ⟪c p.1, p.2 + δ p.1⟫_ℝ ∂ν.prod (normal _)| ≤ (2 * e + √ζ) * b := by
  by_cases hI : Integrable (fun p : Ω × Euc (Fin T × σ) => a p.1 p.2 * ⟪c p.1, p.2 + δ p.1⟫_ℝ) (ν.prod (normal _))
  swap
  · rw [integral_undef hI, abs_zero]; positivity
  set Mv : Ω → ℝ≥0∞ := fun ω => ∑ h, moved (rows σ {h}) fun z => √(a ω (z - δ ω) * exp (⟪δ ω, z⟫_ℝ - ‖δ ω‖ ^ 2 / 2)) with hMv
  set X : Ω → ℝ≥0∞ := fun ω => ∫⁻ y, ‖⟪c ω, y + δ ω⟫_ℝ‖ₑ ^ 2 ∂normal _
  set Z : Ω → ℝ≥0∞ := fun ω => ∫⁻ y, ‖⟪c ω, y⟫_ℝ‖ₑ ^ 2 ∂normal _
  have mM : Measurable Mv := by
    have m1 : Measurable fun p : Ω × Euc (Fin T × σ) => a p.1 (p.2 - δ p.1) := by
      have := ha.comp (measurable_fst.prodMk (measurable_snd.sub (hδ.comp measurable_fst))); exact this
    refine Finset.measurable_sum _ fun h _ => TurnGap.measurable_moved (U := fun _ => rows σ {h}) (by fun_prop)
      (f := fun ω z => √(a ω (z - δ ω) * exp (⟪δ ω, z⟫_ℝ - ‖δ ω‖ ^ 2 / 2))) (m1.coe_nnreal_real.mul ?_).sqrt
    exact (((hδ.comp measurable_fst).inner measurable_snd).sub (((hδ.comp measurable_fst).norm.pow_const 2).div_const 2)).exp
  have mX : Measurable X := Measurable.lintegral_prod_right' (f := fun p : Ω × Euc (Fin T × σ) => ‖⟪c p.1, p.2 + δ p.1⟫_ℝ‖ₑ ^ 2)
    (((hc.comp measurable_fst).inner (measurable_snd.add (hδ.comp measurable_fst))).enorm.pow_const 2)
  have mZ : Measurable Z := Measurable.lintegral_prod_right' (f := fun p : Ω × Euc (Fin T × σ) => ‖⟪c p.1, p.2⟫_ℝ‖ₑ ^ 2)
    (((hc.comp measurable_fst).inner measurable_snd).enorm.pow_const 2)
  have m1 : Measurable fun ω => (good.indicator Mv ω / 2) ^ (1 / 2 : ℝ) := ((mM.indicator hg).div_const 2).pow_const _
  have m2 : Measurable fun ω => goodᶜ.indicator (1 : Ω → ℝ≥0∞) ω := measurable_one.indicator hg.compl
  have mX' : Measurable fun ω => X ω ^ (1 / 2 : ℝ) := mX.pow_const _
  have mZ' : Measurable fun ω => Z ω ^ (1 / 2 : ℝ) := mZ.pow_const _
  have pt : ∀ ω, ‖∫ y, a ω y * ⟪c ω, y + δ ω⟫_ℝ ∂normal _‖ₑ ≤ (good.indicator Mv ω / 2) ^ (1 / 2 : ℝ) * X ω ^ (1 / 2 : ℝ) +
      (good.indicator Mv ω / 2) ^ (1 / 2 : ℝ) * Z ω ^ (1 / 2 : ℝ) + goodᶜ.indicator 1 ω * X ω ^ (1 / 2 : ℝ) := fun ω => by
    obtain ⟨b1, b2⟩ := score_at (ha.comp (measurable_prodMk_left (x := ω))) (h1 ω) (δ ω) (c ω)
    by_cases h : ω ∈ good
    · rw [Set.indicator_of_mem h, ← mul_add]; exact b2.trans le_self_add
    · rw [Set.indicator_of_mem (Set.mem_compl h), Pi.one_apply, one_mul]; exact b1.trans le_add_self
  have s1 : (∫⁻ ω, ((good.indicator Mv ω / 2) ^ (1 / 2 : ℝ)) ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal e := half_le he (by
    simp only [half_sq]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (by simp), ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul (hE.trans_eq ?_)
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm])
  have s2 : (∫⁻ ω, goodᶜ.indicator (1 : Ω → ℝ≥0∞) ω ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal √ζ := half_le (sqrt_nonneg _) (by
    have : ∀ ω, goodᶜ.indicator (1 : Ω → ℝ≥0∞) ω ^ 2 = goodᶜ.indicator 1 ω := fun ω => by
      by_cases h : ω ∈ goodᶜ <;> simp [h]
    simp only [this]
    rw [lintegral_indicator_one hg.compl]
    exact hζ.trans (ENNReal.ofReal_le_ofReal (by rw [Real.sq_sqrt']; exact le_max_left _ _)))
  have s3 : (∫⁻ ω, (X ω ^ (1 / 2 : ℝ)) ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal b := half_le hb (by simpa only [half_sq] using hX)
  have s4 : (∫⁻ ω, (Z ω ^ (1 / 2 : ℝ)) ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal b := half_le hb (by simpa only [half_sq] using hZ)
  rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm, integral_prod _ hI]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono pt).trans ?_)
  have m3 : Measurable fun ω => goodᶜ.indicator (1 : Ω → ℝ≥0∞) ω * X ω ^ (1 / 2 : ℝ) := m2.mul mX'
  have m4 : Measurable fun ω => (good.indicator Mv ω / 2) ^ (1 / 2 : ℝ) * Z ω ^ (1 / 2 : ℝ) := m1.mul mZ'
  rw [lintegral_add_right _ m3, lintegral_add_right _ m4]
  refine (add_le_add (add_le_add ((schwarz ν m1.aemeasurable mX'.aemeasurable).trans (mul_le_mul' s1 s3))
    ((schwarz ν m1.aemeasurable mZ'.aemeasurable).trans (mul_le_mul' s1 s4)))
    ((schwarz ν m2.aemeasurable mX'.aemeasurable).trans (mul_le_mul' s2 s3))).trans_eq ?_
  rw [← ENNReal.ofReal_mul he, ← ENNReal.ofReal_mul (sqrt_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end LowerBounds.Reject.Rests.Share
