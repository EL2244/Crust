import LowerBounds.Reject.Hidden.Statement
/-! # A target that survives noise pays nearly the cut

The one-sided error is a supremum of linear forms. Take the best form for the cut at the shorter shift, read it at a noisy
copy of the response, and rotate the pair of response and noise. -/
noncomputable section
namespace LowerBounds.Reject.Hidden
open MeasureTheory ProbabilityTheory Real
open Gauss (hell)
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ}

theorem tilt_pos (B x : ℝ) : 0 < tilt B x := exp_pos _

@[fun_prop] theorem measurable_tilt {X : Type*} [MeasurableSpace X] {B : ℝ} {g : X → ℝ} (hg : Measurable g) :
    Measurable fun x => tilt B (g x) := by unfold tilt; fun_prop

/-- The projection of the standard normal on a unit vector. -/
theorem lintegral_proj {v : Space d} (hv : ‖v‖ = 1) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F ⟪v, z⟫ ∂normal d = ∫⁻ x, F x ∂gaussianReal 0 1 := by
  have h := IsGaussian.map_eq_gaussianReal (μ := normal d) (innerSL ℝ v)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hv] at h
  simp only [one_pow, Real.toNNReal_one] at h
  rw [← h, lintegral_map hF (innerSL ℝ v).continuous.measurable]
  rfl

theorem lintegral_exp (a : ℝ) : ∫⁻ x, ENNReal.ofReal (exp (a * x)) ∂gaussianReal 0 1 = ENNReal.ofReal (exp (a ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal a) (ae_of_all _ fun _ => (exp_pos _).le)]
  have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) a
  simp only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] at this
  rw [this]

/-- Rotation of the pair of response and noise. -/
theorem rotate {s : ℝ} (h0 : 0 < s) (h1 : s < 1) {F : Space d × Space d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(normal d).prod (normal d) = ∫⁻ p : Space d × Space d,
      F (√(1 - s ^ 2) • p.1 + s • p.2, -s • p.1 + √(1 - s ^ 2) • p.2) ∂(normal d).prod (normal d) := by
  have h := IsGaussian.map_rotation_eq_self (μ := normal d) (by simp) (arcsin s)
  conv_lhs => rw [← h, lintegral_map hF (ContinuousLinearMap.rotation _).continuous.measurable]
  simp only [ContinuousLinearMap.rotation_apply, sin_arcsin (by linarith : -1 ≤ s) h1.le, cos_arcsin]

/-- The two coefficients of the linear form at the ratio `r`. -/
def up (r : ℝ) : ℝ := if r < 1 then 1 - √r else 0
def down (r : ℝ) : ℝ := if r < 1 then 1 / √r - 1 else 0

@[fun_prop] theorem measurable_up : Measurable up :=
  Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
@[fun_prop] theorem measurable_down : Measurable down :=
  Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

theorem root_mem {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : 0 < √r ∧ √r < 1 :=
  ⟨sqrt_pos.2 h0, by rw [sqrt_lt' one_pos]; linarith⟩

theorem up_nonneg {r : ℝ} (h0 : 0 < r) : 0 ≤ up r := by
  unfold up; split_ifs with h
  · linarith [(root_mem h0 h).2]
  · exact le_rfl

theorem down_nonneg {r : ℝ} (h0 : 0 < r) : 0 ≤ down r := by
  unfold down; split_ifs with h
  · obtain ⟨a, b⟩ := root_mem h0 h
    rw [sub_nonneg, le_div_iff₀ a]; linarith
  · exact le_rfl

theorem form_le {r q g b : ℝ} (h0 : 0 < r) (hq : 0 ≤ q) (hb : q ≤ b) (hg : 0 ≤ g) : up r * g ≤ hell q g + down r * b := by
  have hd := mul_le_mul_of_nonneg_left hb (down_nonneg h0)
  refine le_trans ?_ (add_le_add_right hd _)
  unfold up down hell; split_ifs with h
  · obtain ⟨a, -⟩ := root_mem h0 h
    generalize √r = u at *
    have e1 := sq_sqrt hq
    have e2 := sq_sqrt hg
    generalize √q = x at *
    generalize √g = y at *
    subst e1 e2
    have : (x - y) ^ 2 + (1 / u - 1) * x ^ 2 - (1 - u) * y ^ 2 = (x - u * y) ^ 2 / u := by field_simp; ring
    have : 0 ≤ (x - u * y) ^ 2 / u := by positivity
    linarith
  · simpa using sq_nonneg _

theorem form_eq {r : ℝ} (h0 : 0 < r) : up r = (if r < 1 then hell 1 r else 0) + down r * r ∧ down r * r ≤ 1 := by
  unfold up down hell; split_ifs with h
  · obtain ⟨a, b⟩ := root_mem h0 h
    have e := sq_sqrt h0.le
    rw [sqrt_one]
    generalize √r = u at *
    subst e
    have : (1 / u - 1) * u ^ 2 = u - u ^ 2 := by field_simp
    rw [this]
    exact ⟨by ring, by nlinarith⟩
  · simp

theorem smoothed_holds : Smoothed := by
  intro d t B M s f G hM h0 h1 hf hG hfin hblur
  set c := √(1 - s ^ 2) with hc
  have hcc : c ^ 2 = 1 - s ^ 2 := sq_sqrt (by nlinarith)
  let r : ℝ → ℝ := fun x => M / f * tilt (B * c) x
  have r0 : ∀ x, 0 < r x := fun x => mul_pos (div_pos hM hf) (tilt_pos _ _)
  have mr : Measurable r := by unfold r; fun_prop
  have mi : Measurable fun z : Space d => ⟪t.v, z⟫ := (innerSL ℝ t.v).continuous.measurable
  have back : ∀ y w : Space d, c • (c • y + s • w) - s • (-s • y + c • w) = y := fun y w => by
    have : c • (c • y + s • w) - s • (-s • y + c • w) = (c ^ 2 + s ^ 2) • y := by module
    rw [this, hcc, sub_add_cancel, one_smul]
  have mx : Measurable fun p : Space d × Space d => ⟪t.v, c • p.1 - s • p.2⟫ := mi.comp (by fun_prop)
  -- the form at a noisy copy
  have step : ∫⁻ p : Space d × Space d, ENNReal.ofReal (up (r ⟪t.v, c • p.1 - s • p.2⟫)) * G p.1 ∂(normal d).prod (normal d) ≤
      t.error B M G + ∫⁻ p : Space d × Space d, ENNReal.ofReal (down (r ⟪t.v, c • p.1 - s • p.2⟫) * (M * tilt B ⟪t.v, p.1⟫))
        ∂(normal d).prod (normal d) := by
    have mk := t.measurable
    have mh : Measurable fun z => ENNReal.ofReal (hell (M * t.keep z * tilt B ⟪t.v, z⟫) (G z).toReal) := by
      unfold hell; fun_prop
    rw [Test.error, ← one_mul (∫⁻ z, _ ∂normal d), ← measure_univ (μ := normal d), mul_comm, ← lintegral_one,
      ← lintegral_prod_mul mh.aemeasurable measurable_const.aemeasurable, 
      ← lintegral_add_right _ (by fun_prop)]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_lt_top hG hfin)] with p hp
    have k := t.chance p.1
    have b0 := mul_pos hM (tilt_pos B ⟪t.v, p.1⟫)
    rw [mul_one, ← ENNReal.ofReal_toReal hp.ne, ← ENNReal.ofReal_mul (up_nonneg (r0 _)), ENNReal.toReal_ofReal
      ENNReal.toReal_nonneg, ← ENNReal.ofReal_add (show 0 ≤ hell _ _ from sq_nonneg _) (mul_nonneg (down_nonneg (r0 _)) b0.le)]
    refine ENNReal.ofReal_le_ofReal (form_le (r0 _) ?_ ?_ ENNReal.toReal_nonneg)
    · have := k.1; have := tilt_pos B ⟪t.v, p.1⟫; positivity
    · nlinarith [k.2]
  -- the part of the target
  have left : ENNReal.ofReal f * ∫⁻ x, ENNReal.ofReal (up (r x)) ∂gaussianReal 0 1 ≤
      ∫⁻ p : Space d × Space d, ENNReal.ofReal (up (r ⟪t.v, c • p.1 - s • p.2⟫)) * G p.1 ∂(normal d).prod (normal d) := by
    rw [rotate h0 h1 (by fun_prop), ← hc]
    simp only [back]
    rw [lintegral_prod _ (by fun_prop), ← lintegral_proj t.unit (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun y => ?_
    dsimp only
    rw [lintegral_const_mul _ (by fun_prop), mul_comm]
    exact mul_le_mul_right (hblur _) _
  -- the part of the shifted normal
  have right : ∫⁻ p : Space d × Space d, ENNReal.ofReal (down (r ⟪t.v, c • p.1 - s • p.2⟫) * (M * tilt B ⟪t.v, p.1⟫))
      ∂(normal d).prod (normal d) = ENNReal.ofReal f * ∫⁻ x, ENNReal.ofReal (down (r x) * r x) ∂gaussianReal 0 1 := by
    rw [rotate h0 h1 (by fun_prop), ← hc]
    simp only [back]
    rw [lintegral_prod _ (by fun_prop), ← lintegral_proj t.unit (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun y => ?_
    have d0 := down_nonneg (r0 ⟪t.v, y⟫)
    have e : ∀ w : Space d, ENNReal.ofReal (down (r ⟪t.v, y⟫) * (M * tilt B ⟪t.v, c • y + s • w⟫)) =
        ENNReal.ofReal (down (r ⟪t.v, y⟫) * M * exp (B * c * ⟪t.v, y⟫ - B ^ 2 / 2)) *
          ENNReal.ofReal (exp (B * s * ⟪t.v, w⟫)) := fun w => by
      rw [← ENNReal.ofReal_mul (by positivity), inner_add_right, inner_smul_right, inner_smul_right, tilt, mul_assoc _ (exp _),
        ← exp_add, mul_assoc]
      congr 4; ring
    simp only [e]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_proj t.unit (F := fun x => ENNReal.ofReal (exp (B * s * x)))
      (by fun_prop), lintegral_exp, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hf.le, mul_assoc _ (exp _),
      ← exp_add]
    congr 1
    have : B * c * ⟪t.v, y⟫ - B ^ 2 / 2 + (B * s) ^ 2 / 2 = B * c * ⟪t.v, y⟫ - (B * c) ^ 2 / 2 := by
      rw [mul_pow B c, hcc]; ring
    rw [this]
    simp only [r, tilt]
    field_simp
  have split : ∫⁻ x, ENNReal.ofReal (up (r x)) ∂gaussianReal 0 1 =
      deficit (B * c) (M / f) + ∫⁻ x, ENNReal.ofReal (down (r x) * r x) ∂gaussianReal 0 1 := by
    rw [deficit, ← lintegral_add_right _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [(form_eq (r0 x)).1, ENNReal.ofReal_add (by split_ifs; exacts [sq_nonneg _, le_rfl])
      (mul_nonneg (down_nonneg (r0 x)) (r0 x).le)]
  have fin : ∫⁻ x, ENNReal.ofReal (down (r x) * r x) ∂gaussianReal 0 1 ≤ 1 :=
    lintegral_le_const (ae_of_all _ fun x => ENNReal.ofReal_le_one.2 (form_eq (r0 x)).2)
  have := left.trans step
  rw [right, split, mul_add] at this
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top fin))).1 this

end LowerBounds.Reject.Hidden
