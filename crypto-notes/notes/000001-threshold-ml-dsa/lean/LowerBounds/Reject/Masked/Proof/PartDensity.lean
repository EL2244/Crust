import LowerBounds.Reject.Masked.Proof.Defs
/-! # A normal density under a normal shift -/
noncomputable section
namespace LowerBounds.Reject.Masked.PartNorm
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal InnerProductSpace

/-- The centred normal density of variance `v`. -/
def pdf (v x : ℝ) : ℝ := gaussianPDFReal 0 v.toNNReal x

theorem pdf_eq {v : ℝ} (hv : 0 ≤ v) (x : ℝ) : pdf v x = (√(2 * π * v))⁻¹ * exp (-x ^ 2 / (2 * v)) := by
  simp [pdf, gaussianPDFReal, Real.coe_toNNReal v hv]

theorem pdf_nonneg (v x : ℝ) : 0 ≤ pdf v x := gaussianPDFReal_nonneg _ _ _

theorem measurable_pdf : Measurable fun p : ℝ × ℝ => pdf p.1 p.2 := by
  unfold pdf gaussianPDFReal; fun_prop

theorem const_le {v₀ v : ℝ} (h0 : 0 < v₀) (h : v₀ ≤ v) : (√(2 * π * v))⁻¹ ≤ (√(2 * π * v₀))⁻¹ :=
  inv_anti₀ (by positivity) (sqrt_le_sqrt (by gcongr))

theorem pdf_le {v₀ v : ℝ} (h0 : 0 < v₀) (h : v₀ ≤ v) (x : ℝ) : pdf v x ≤ (√(2 * π * v₀))⁻¹ := by
  have hv := h0.trans_le h
  rw [pdf_eq hv.le]
  refine (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 ?_)).trans (const_le h0 h)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg x)) (by positivity)

theorem abs_mul_pdf_le {v₀ v : ℝ} (h0 : 0 < v₀) (h : v₀ ≤ v) (h1 : v ≤ 1) (x : ℝ) :
    |x| * pdf v x ≤ (√(2 * π * v₀))⁻¹ := by
  have hv := h0.trans_le h
  rw [pdf_eq hv.le, mul_left_comm]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans (const_le h0 h)
  have e1 : exp (-x ^ 2 / (2 * v)) ≤ exp (-(x ^ 2 / 2)) := by
    rw [exp_le_exp, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
  have e2 : |x| ≤ exp (x ^ 2 / 2) := by
    have := add_one_le_exp (x ^ 2 / 2)
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  calc |x| * exp (-x ^ 2 / (2 * v)) ≤ exp (x ^ 2 / 2) * exp (-(x ^ 2 / 2)) := by gcongr
    _ = 1 := by rw [← exp_add]; simp

theorem hasDerivAt_pdf {v : ℝ} (hv : 0 < v) (x : ℝ) : HasDerivAt (pdf v) (-(x / v) * pdf v x) x := by
  have e : pdf v = fun x => (√(2 * π * v))⁻¹ * exp (-x ^ 2 / (2 * v)) := funext (pdf_eq hv.le)
  have h : HasDerivAt (fun y : ℝ => -y ^ 2 / (2 * v)) (-(x / v)) x :=
    HasDerivAt.congr_deriv (((hasDerivAt_pow 2 x).neg).div_const (2 * v)) (by push_cast; field_simp)
  rw [e]
  exact HasDerivAt.congr_deriv (h.exp.const_mul _) (by ring)

/-- A normal density times the standard one is a multiple of a normal density. -/
theorem tilt {v : ℝ} (hv : 0 < v) (m r : ℝ) (F : ℝ → ℝ) :
    ∫ x, F x * pdf v (m + r * x) ∂gaussianReal 0 1 =
      pdf (v + r ^ 2) m * ∫ x, F x ∂gaussianReal (-(m * r / (v + r ^ 2))) (v / (v + r ^ 2)).toNNReal := by
  have hV : 0 < v + r ^ 2 := by positivity
  have hq : 0 < v / (v + r ^ 2) := by positivity
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul (by simpa using hq), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have c : (√(2 * π))⁻¹ * (√(2 * π * v))⁻¹ = (√(2 * π * (v + r ^ 2)))⁻¹ * (√(2 * π * (v / (v + r ^ 2))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
    congr 2; field_simp
  have e : exp (-x ^ 2 / 2) * exp (-(m + r * x) ^ 2 / (2 * v)) =
      exp (-m ^ 2 / (2 * (v + r ^ 2))) * exp (-(x - -(m * r / (v + r ^ 2))) ^ 2 / (2 * (v / (v + r ^ 2)))) := by
    rw [← exp_add, ← exp_add]; congr 1; field_simp; ring
  simp only [smul_eq_mul, pdf_eq hv.le, pdf_eq hV.le, gaussianPDFReal, Real.coe_toNNReal _ hq.le, NNReal.coe_one, mul_one,
    sub_zero]
  linear_combination (F x * (exp (-x ^ 2 / 2) * exp (-(m + r * x) ^ 2 / (2 * v)))) * c +
    (F x * ((√(2 * π * (v + r ^ 2)))⁻¹ * (√(2 * π * (v / (v + r ^ 2))))⁻¹)) * e

theorem gauss_scale (r : ℝ) : gaussianReal 0 (r ^ 2).toNNReal = (gaussianReal 0 1).map (r * ·) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg r))

variable {α : Type} [Fintype α]

theorem integral_form (w : Euc α) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ y, F ⟪w, y⟫_ℝ ∂normal α = ∫ x, F (‖w‖ * x) ∂gaussianReal 0 1 := by
  rw [← integral_map (φ := fun y => ⟪w, y⟫_ℝ) (by fun_prop) hF.aestronglyMeasurable, map_inner, gauss_scale,
    integral_map (by fun_prop) hF.aestronglyMeasurable]

theorem measurable_shifted (v m : ℝ) : Measurable fun t => pdf v (m + t) :=
  measurable_pdf.comp (measurable_const.prodMk (measurable_const.add measurable_id))

theorem mean_one {v : ℝ} (hv : 0 < v) (m : ℝ) (w : Euc α) :
    ∫ y, pdf v (m + ⟪w, y⟫_ℝ) ∂normal α = pdf (v + ‖w‖ ^ 2) m := by
  rw [integral_form w (measurable_shifted v m)]
  simpa using tilt hv m ‖w‖ fun _ => 1

theorem mean_self {v : ℝ} (hv : 0 < v) (m : ℝ) (w : Euc α) :
    ∫ y, ⟪w, y⟫_ℝ * pdf v (m + ⟪w, y⟫_ℝ) ∂normal α = -(‖w‖ ^ 2 * m / (v + ‖w‖ ^ 2)) * pdf (v + ‖w‖ ^ 2) m := by
  rw [integral_form w (F := fun t => t * pdf v (m + t)) (measurable_id.mul (measurable_shifted v m)),
    tilt hv m ‖w‖ fun x => ‖w‖ * x, integral_const_mul, integral_id_gaussianReal]
  ring

theorem integrable_form (e : Euc α) : Integrable (fun y => ⟪e, y⟫_ℝ) (normal α) :=
  (innerSL ℝ e).integrable_comp IsGaussian.integrable_id

theorem integrable_pdf {v : ℝ} (hv : 0 < v) (m : ℝ) (w : Euc α) :
    Integrable (fun y => pdf v (m + ⟪w, y⟫_ℝ)) (normal α) :=
  Integrable.of_bound ((measurable_shifted v m).comp (by fun_prop)).aestronglyMeasurable _
    (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (pdf_nonneg _ _)]; exact pdf_le hv le_rfl _)

theorem integrable_form_pdf {v : ℝ} (hv : 0 < v) (m : ℝ) (e w : Euc α) :
    Integrable (fun y => ⟪e, y⟫_ℝ * pdf v (m + ⟪w, y⟫_ℝ)) (normal α) :=
  (integrable_form e).mul_bdd ((measurable_shifted v m).comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (pdf_nonneg _ _)]; exact pdf_le hv le_rfl _)

/-- The part of `e` that is orthogonal to `w`. -/
theorem inner_rest (e w : Euc α) : ⟪e - (⟪e, w⟫_ℝ / ‖w‖ ^ 2) • w, w⟫_ℝ = 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by simpa using hw), sub_self]

theorem mean_form {v : ℝ} (hv : 0 < v) (m : ℝ) (e w : Euc α) :
    ∫ y, ⟪e, y⟫_ℝ * pdf v (m + ⟪w, y⟫_ℝ) ∂normal α = -(⟪e, w⟫_ℝ * m / (v + ‖w‖ ^ 2)) * pdf (v + ‖w‖ ^ 2) m := by
  set c := ⟪e, w⟫_ℝ / ‖w‖ ^ 2 with hc
  have h0 : ∫ y, ⟪e - c • w, y⟫_ℝ * pdf v (m + ⟪w, y⟫_ℝ) ∂normal α = 0 := by
    have hm : Measurable fun p : ℝ × ℝ => p.1 * pdf v (m + p.2) :=
      measurable_fst.mul ((measurable_shifted v m).comp measurable_snd)
    have := integral_map (μ := normal α) (φ := fun y => (⟪e - c • w, y⟫_ℝ, ⟪w, y⟫_ℝ)) (by fun_prop) hm.aestronglyMeasurable
    rw [← this, map_inner_pair (inner_rest e w), integral_prod_mul (fun x : ℝ => x) fun t => pdf v (m + t),
      integral_id_gaussianReal, zero_mul]
  have e1 : ∀ y, ⟪e, y⟫_ℝ * pdf v (m + ⟪w, y⟫_ℝ) =
      ⟪e - c • w, y⟫_ℝ * pdf v (m + ⟪w, y⟫_ℝ) + c * (⟪w, y⟫_ℝ * pdf v (m + ⟪w, y⟫_ℝ)) := fun y => by
    rw [inner_sub_left, real_inner_smul_left]; ring
  have e2 : c * ‖w‖ ^ 2 = ⟪e, w⟫_ℝ := by
    have := inner_rest e w
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
    linarith
  simp_rw [e1]
  rw [integral_add (integrable_form_pdf hv m _ w) ((integrable_form_pdf hv m w w).const_mul c), h0, integral_const_mul,
    mean_self hv, ← e2]
  ring

end LowerBounds.Reject.Masked.PartNorm
