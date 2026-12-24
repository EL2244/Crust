import LowerBounds.Reject.Gauss.Proof.Point
/-! # A map does not raise the Hellinger distance -/
noncomputable section
namespace LowerBounds.Reject.Masked.Witness
open MeasureTheory Real
open LowerBounds.Reject.Gauss (hell measurable_hell)
open scoped ENNReal NNReal

theorem two_mul_le_scaled (a b : ℝ≥0) (t : ℝ≥0∞) : 2 * ((a : ℝ≥0∞) * b) ≤ t * (a * a) + t⁻¹ * (b * b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rcases eq_or_ne t 0 with rfl | h0
  · simp [hb]
  rcases eq_or_ne t ∞ with rfl | h1
  · simp [ha]
  lift t to ℝ≥0 using h1
  have ht : t ≠ 0 := by simpa using h0
  rw [← ENNReal.coe_inv ht]
  norm_cast
  have ht' : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht
  rw [← NNReal.coe_le_coe]
  push_cast
  have : (t : ℝ) * (a * a) + (t : ℝ)⁻¹ * (b * b) - 2 * (a * b) = (t * a - b) ^ 2 / t := by field_simp; ring
  linarith [show 0 ≤ ((t : ℝ) * a - b) ^ 2 / t by positivity]

theorem scaled_le_two_mul (p q : ℝ≥0) :
    (q : ℝ≥0∞) / p * (p * p) + ((q : ℝ≥0∞) / p)⁻¹ * (q * q) ≤ 2 * ((p : ℝ≥0∞) * q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rcases eq_or_ne p 0 with rfl | hp
  · simp [ENNReal.div_zero (by simpa using hq : (q : ℝ≥0∞) ≠ 0)]
  rw [← ENNReal.coe_div hp, ← ENNReal.coe_inv (div_ne_zero hq hp)]
  norm_cast
  refine le_of_eq ?_
  field_simp; ring

theorem hell_add (a b : ℝ≥0) :
    ENNReal.ofReal (hell (a * a) (b * b)) + 2 * ((a : ℝ≥0∞) * b) = a * a + b * b := by
  have e : hell (a * a) (b * b) = (a * a + b * b : ℝ≥0) - (2 * (a * b) : ℝ≥0) := by
    rw [hell, sqrt_mul_self a.coe_nonneg, sqrt_mul_self b.coe_nonneg]; push_cast; ring
  have h : (2 * (a * b) : ℝ≥0) ≤ a * a + b * b := by
    rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]
  rw [e, ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  exact_mod_cast tsub_add_cancel_of_le (ENNReal.coe_le_coe.2 h)

/-- If `f ν` and `g ν` have images with densities `F` and `G`, these lie no further apart than `f` and `g`. -/
theorem hell_map {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] (ν : Measure X) (lam : Measure Z) {T : X → Z}
    (hT : Measurable T) {f g : X → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (fi : ∫⁻ x, f x ∂ν ≠ ∞)
    (gi : ∫⁻ x, g x ∂ν ≠ ∞) {F G : Z → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (eF : (ν.withDensity fun x => f x).map T = lam.withDensity F)
    (eG : (ν.withDensity fun x => g x).map T = lam.withDensity G) :
    ∫⁻ z, ENNReal.ofReal (hell (F z).toReal (G z).toReal) ∂lam ≤ ∫⁻ x, ENNReal.ofReal (hell (f x) (g x)) ∂ν := by
  have push : ∀ {f : X → ℝ≥0} {F : Z → ℝ≥0∞}, Measurable f → Measurable F →
      (ν.withDensity fun x => f x).map T = lam.withDensity F → ∀ {t : Z → ℝ≥0∞}, Measurable t →
      ∫⁻ x, t (T x) * f x ∂ν = ∫⁻ z, t z * F z ∂lam := fun {f F} hf hF e t ht => by
    have := congrArg (fun μ => ∫⁻ z, t z ∂μ) e
    simp only [lintegral_map ht hT] at this
    rw [lintegral_withDensity_eq_lintegral_mul _ hf.coe_nnreal_ennreal (g := fun a => t (T a)) (ht.comp hT),
      lintegral_withDensity_eq_lintegral_mul _ hF ht] at this
    simpa only [Pi.mul_apply, Function.comp, mul_comm] using this
  have mF : ∫⁻ z, F z ∂lam = ∫⁻ x, f x ∂ν := by simpa using (push hf hF eF (t := fun _ => 1) measurable_const).symm
  have mG : ∫⁻ z, G z ∂lam = ∫⁻ x, g x ∂ν := by simpa using (push hg hG eG (t := fun _ => 1) measurable_const).symm
  let p : Z → ℝ≥0 := fun z => NNReal.sqrt (F z).toNNReal
  let q : Z → ℝ≥0 := fun z => NNReal.sqrt (G z).toNNReal
  have hp : Measurable p := NNReal.continuous_sqrt.measurable.comp hF.ennreal_toNNReal
  have hq : Measurable q := NNReal.continuous_sqrt.measurable.comp hG.ennreal_toNNReal
  have sq : ∀ a : ℝ≥0, (NNReal.sqrt a : ℝ≥0∞) * NNReal.sqrt a = a := fun a => by
    rw [← ENNReal.coe_mul, NNReal.mul_self_sqrt]
  have sq' : ∀ a : ℝ≥0, (NNReal.sqrt a : ℝ) * NNReal.sqrt a = a := fun a => by
    rw [← NNReal.coe_mul, NNReal.mul_self_sqrt]
  have fin : ∀ᵐ z ∂lam, F z = p z * p z ∧ G z = q z * q z := by
    filter_upwards [ae_lt_top hF (mF ▸ fi), ae_lt_top hG (mG ▸ gi)] with z h1 h2
    exact ⟨by rw [sq, ENNReal.coe_toNNReal h1.ne], by rw [sq, ENNReal.coe_toNNReal h2.ne]⟩
  have hpq : Measurable fun z => 2 * ((p z : ℝ≥0∞) * q z) := by fun_prop
  have eZ : ∫⁻ z, ENNReal.ofReal (hell (F z).toReal (G z).toReal) ∂lam + ∫⁻ z, 2 * ((p z : ℝ≥0∞) * q z) ∂lam =
      ∫⁻ x, f x ∂ν + ∫⁻ x, g x ∂ν := by
    rw [← lintegral_add_right _ hpq, ← mF, ← mG, ← lintegral_add_left hF]
    refine lintegral_congr_ae (fin.mono fun z hz => ?_)
    have := hell_add (p z) (q z)
    rw [sq', sq', ← hz.1, ← hz.2] at this
    exact this
  have hab : Measurable fun x => 2 * ((NNReal.sqrt (f x) : ℝ≥0∞) * NNReal.sqrt (g x)) :=
    ((NNReal.continuous_sqrt.measurable.comp hf).coe_nnreal_ennreal.mul
      (NNReal.continuous_sqrt.measurable.comp hg).coe_nnreal_ennreal).const_mul _
  have eX : ∫⁻ x, ENNReal.ofReal (hell (f x) (g x)) ∂ν + ∫⁻ x, 2 * ((NNReal.sqrt (f x) : ℝ≥0∞) * NNReal.sqrt (g x)) ∂ν =
      ∫⁻ x, f x ∂ν + ∫⁻ x, g x ∂ν := by
    rw [← lintegral_add_right _ hab, ← lintegral_add_left hf.coe_nnreal_ennreal]
    refine lintegral_congr fun x => ?_
    have := hell_add (NNReal.sqrt (f x)) (NNReal.sqrt (g x))
    rwa [sq', sq', sq, sq] at this
  have ht : Measurable fun z => (q z : ℝ≥0∞) / p z := hq.coe_nnreal_ennreal.div hp.coe_nnreal_ennreal
  have le : ∫⁻ x, 2 * ((NNReal.sqrt (f x) : ℝ≥0∞) * NNReal.sqrt (g x)) ∂ν ≤ ∫⁻ z, 2 * ((p z : ℝ≥0∞) * q z) ∂lam := by
    refine (lintegral_mono fun x => two_mul_le_scaled _ _ ((q (T x) : ℝ≥0∞) / p (T x))).trans ?_
    simp only [sq]
    have h1 : Measurable fun x => (q (T x) : ℝ≥0∞) / p (T x) * f x := (ht.comp hT).mul hf.coe_nnreal_ennreal
    have h2 : Measurable fun z => (q z : ℝ≥0∞) / p z * F z := ht.mul hF
    have h3 : Measurable fun z => ((q z : ℝ≥0∞) / p z)⁻¹ := ht.inv
    rw [lintegral_add_left h1, push hf hF eF ht, push hg hG eG h3, ← lintegral_add_left h2]
    refine lintegral_mono_ae (fin.mono fun z hz => ?_)
    rw [hz.1, hz.2]; exact scaled_le_two_mul _ _
  have top : ∫⁻ z, 2 * ((p z : ℝ≥0∞) * q z) ∂lam ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨fi, gi⟩) (eZ ▸ le_add_self)
  exact ENNReal.le_of_add_le_add_right top (eZ.trans_le (eX ▸ add_le_add_right le _))

end LowerBounds.Reject.Masked.Witness
