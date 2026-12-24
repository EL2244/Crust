import Common.Tools.SpectrumTilt
import Common.Tools.GaussVec
import Common.Hardness
/-! # From exponentials of linear forms to exponentials of squares

The value exp(y²/2) is the mean of exp(g y) over a standard normal g. So a bound between two distributions on all exponentials of linear forms
carries over to exponentials of sums of squares of linear forms. -/
noncomputable section
namespace RimeCapped.Check
open Classical Finset MeasureTheory ProbabilityTheory Real Common Common.Subgaussian Common.Spectrum
open scoped ENNReal

theorem lintegral_pi_prod {ι : Type} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {f : ι → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) : ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ (fun i (x : ι → ℝ) => f i (x i)) (iIndepFun_pi fun i => (hf i).aemeasurable)
    fun i => (hf i).comp (measurable_pi_apply i)]
  exact prod_congr rfl fun i _ => (measurePreserving_eval μ i).lintegral_comp (hf i)

/-- The tilted generating function of a real Gaussian. -/
theorem lintegral_tilt {v μ : ℝ} (hv : 0 < v) (hμ : 0 ≤ μ) (u : ℝ) :
    ∫⁻ y, .ofReal (exp (-μ * y ^ 2 + u * y)) ∂gaussianReal 0 v.toNNReal = .ofReal (normalTilt v μ u) := by
  set D := 1 + 2 * μ * v with hD
  have D0 : 0 < D := by positivity
  have key (y : ℝ) : gaussianPDF 0 v.toNNReal y * .ofReal (exp (-μ * y ^ 2 + u * y)) =
      .ofReal (normalTilt v μ u) * gaussianPDF (u * v / D) (v / D).toNNReal y := by
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..), ← ENNReal.ofReal_mul (normalTilt_nonneg ..)]
    congr 1
    rw [gaussianPDFReal, gaussianPDFReal, normalTilt, ← hD, coe_toNNReal _ hv.le, coe_toNNReal _ (div_pos hv D0).le, mul_assoc, ← exp_add,
      mul_mul_mul_comm, ← exp_add, ← mul_inv, ← sqrt_mul D0.le]
    congr 2
    · congr 1; field_simp
    · field_simp; rw [hD]; ring
  rw [gaussianReal_of_var_ne_zero _ (toNNReal_pos.2 hv).ne', lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  simp only [Pi.mul_apply, key]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ (toNNReal_pos.2 (div_pos hv D0)).ne', mul_one]

/-- Independent values with the tilt bound, against a real Gaussian vector. -/
theorem tilt_block {n : ℕ} {p : PMF ℤ} {f : ℤ → ℝ} {σ μ : ℝ} {C : ℝ≥0∞} (hσ : 0 < σ) (hμ : 0 ≤ μ) (h : TiltAt p f (σ ^ 2) μ C) (a : Vec n ℝ) :
    mean (each _ fun _ => p) (fun x : Vec n ℤ => .ofReal (exp (∑ i, (-μ * f (x i) ^ 2 + a i * f (x i))))) ≤
      C ^ (n * 256) * ∫⁻ y, .ofReal (exp (∑ i, (-μ * y i ^ 2 + a i * y i))) ∂normal n σ := by
  simp only [ofReal_exp_sum]
  rw [Gauss.mean_each_prod _ fun i z => .ofReal (exp (-μ * f z ^ 2 + a i * f z)), normal,
    lintegral_pi_prod _ (f := fun i y => .ofReal (exp (-μ * y ^ 2 + a i * y))) fun i => by fun_prop]
  simp only [lintegral_tilt (sq_pos_of_pos hσ) hμ]
  refine (prod_le_prod' fun i _ => h (a i)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

variable {X E κ : Type} [Countable X] [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]

theorem exp_square (b y : ℝ) : ENNReal.ofReal (exp (b + y ^ 2 / 2)) = ∫⁻ g, .ofReal (w g) * .ofReal (exp (b + g * y)) := by
  have e (g : ℝ) : ENNReal.ofReal (w g) * .ofReal (exp (b + g * y)) = .ofReal (exp b) * .ofReal (w g * exp (y * g)) := by
    rw [← ENNReal.ofReal_mul (w_pos g).le, ← ENNReal.ofReal_mul (exp_pos _).le, exp_add, mul_left_comm, mul_comm g]
  simp only [e]
  rw [lintegral_const_mul _ (measurable_w_lin _), lintegral_w_lin, ← ENNReal.ofReal_mul (exp_pos _).le, exp_add]

theorem squares {P : PMF X} {φ : X → E} {ν : Measure E} [SFinite ν] {h : E → ℝ} {C : ℝ≥0∞} (hh : Measurable h)
    (hm : ∀ l : E →ₗ[ℝ] ℝ, Measurable l)
    (base : ∀ l : E →ₗ[ℝ] ℝ, mean P (fun x => .ofReal (exp (h (φ x) + l (φ x)))) ≤ C * ∫⁻ y, .ofReal (exp (h y + l y)) ∂ν)
    (L : κ → E →ₗ[ℝ] ℝ) (s : Finset κ) : ∀ l : E →ₗ[ℝ] ℝ,
    mean P (fun x => .ofReal (exp (h (φ x) + l (φ x) + ∑ k ∈ s, L k (φ x) ^ 2 / 2))) ≤
      C * ∫⁻ y, .ofReal (exp (h y + l y + ∑ k ∈ s, L k y ^ 2 / 2)) ∂ν := by
  induction s using Finset.induction_on with
  | empty => simpa using base
  | insert j s hj ih =>
    intro l
    let F (y : E) (g : ℝ) : ℝ≥0∞ := .ofReal (w g) * .ofReal (exp (h y + (l + g • L j) y + ∑ k ∈ s, L k y ^ 2 / 2))
    have key (y : E) : ENNReal.ofReal (exp (h y + l y + ∑ k ∈ insert j s, L k y ^ 2 / 2)) = ∫⁻ g, F y g := by
      rw [sum_insert hj, add_comm (L j y ^ 2 / 2), ← add_assoc, exp_square]
      refine lintegral_congr fun g => ?_
      simp only [F, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      congr 3; ring
    have hw : Measurable w := Continuous.measurable (by unfold w; fun_prop)
    have hl := hm l
    have hL := fun k => hm (L k)
    have hF : Measurable (Function.uncurry F) := by
      have : Measurable fun y => ∑ k ∈ s, L k y ^ 2 / 2 := Finset.measurable_sum _ fun k _ => ((hL k).pow_const 2).div_const 2
      have := hL j
      simp only [F, Function.uncurry_def, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      fun_prop
    simp only [key]
    rw [mean_lintegral P (fun x => F (φ x)) fun x => hF.of_uncurry_left, lintegral_lintegral_swap hF.aemeasurable,
      ← lintegral_const_mul _ hF.lintegral_prod_left]
    refine lintegral_mono fun g => ?_
    have hg : Measurable fun y => ENNReal.ofReal (exp (h y + (l + g • L j) y + ∑ k ∈ s, L k y ^ 2 / 2)) :=
      ((hh.add (hm _)).add (Finset.measurable_sum _ fun k _ => ((hL k).pow_const 2).div_const 2)).exp.ennreal_ofReal
    simp only [F]
    rw [mean_mul, lintegral_const_mul _ hg, mul_left_comm]
    exact mul_le_mul_right (ih _) _
end RimeCapped.Check
