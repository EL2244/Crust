import RimeCapped.Witness.QuadraticPlan
import RimeCapped.Proof.Check.Squares
import Common.Tools.QuadraticBasis
/-! # The mean of the exponential of a quadratic form, by eigenvalues -/
noncomputable section
namespace RimeCapped.Wit
open Finset MeasureTheory ProbabilityTheory Real Matrix WithLp
open scoped ENNReal
variable {n : ℕ}

/-- A map that keeps squared lengths keeps the law of independent standard normal coordinates. -/
theorem lintegral_turn (e : Fin n → Fin n → ℝ) (h : ∀ x : Fin n → ℝ, ∑ i, x i ^ 2 = ∑ k, (∑ i, e k i * x i) ^ 2) {F : (Fin n → ℝ) → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ x, F (fun k => ∑ i, e k i * x i) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      ∫⁻ x, F x ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  let f : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := ⟨toEuclideanLin (of e), fun x => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [norm_eq_abs, sq_abs]
    exact congrArg _ (h x.ofLp).symm⟩
  have m : Measurable fun y : EuclideanSpace ℝ (Fin n) => F y.ofLp := hF.comp (by fun_prop)
  have a := lintegral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin n))) m (f.toLinearIsometryEquiv rfl).continuous.measurable
  rw [stdGaussian_map, ← map_pi_eq_stdGaussian, lintegral_map m (by fun_prop)] at a
  exact (a.trans (lintegral_map (m.comp (f.toLinearIsometryEquiv rfl).continuous.measurable) (by fun_prop))).symm
theorem lintegral_square {u : ℝ} (hu : 2 * u < 1) : ∫⁻ y, .ofReal (exp (u * y ^ 2)) ∂gaussianReal 0 1 = .ofReal (√(1 - 2 * u))⁻¹ := by
  set D := 1 - 2 * u with hD
  have D0 : 0 < D := by linarith
  have key (y : ℝ) : gaussianPDF 0 1 y * .ofReal (exp (u * y ^ 2)) = .ofReal (√D)⁻¹ * gaussianPDF 0 (1 / D).toNNReal y := by
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [gaussianPDFReal, gaussianPDFReal, coe_toNNReal _ (one_div_pos.2 D0).le, mul_assoc, ← exp_add, ← mul_assoc, ← mul_inv, ← sqrt_mul D0.le]
    congr 2
    · congr 1; simp only [NNReal.coe_one]; field_simp
    · simp only [NNReal.coe_one]; field_simp; rw [hD]; ring
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  simp only [Pi.mul_apply, key]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ (toNNReal_pos.2 (one_div_pos.2 D0)).ne', mul_one]
/-- For u ≥ 0 this follows from log x ≤ (x - 1/x)/2 at x = 1/(1 - 2 u), and for u ≤ 0 from log (1 + x) ≥ 2 x/(x + 2). -/
theorem inv_sqrt_le {u L : ℝ} (hu : u ≤ L) (h0 : 0 ≤ L) (h1 : 2 * L < 1) : (√(1 - 2 * u))⁻¹ ≤ exp (u + u ^ 2 / (1 - 2 * L)) := by
  have D0 : 0 < 1 - 2 * u := by linarith
  have E0 : 0 < 1 - 2 * L := by linarith
  have key : -log (1 - 2 * u) ≤ 2 * (u + u ^ 2 / (1 - 2 * L)) := by
    rcases le_total 0 u with p | p
    · have x1 : 1 ≤ (1 - 2 * u)⁻¹ := one_le_inv₀ D0 |>.2 (by linarith)
      have s := self_le_sinh_iff.2 (log_nonneg x1)
      rw [sinh_log (by positivity), inv_inv, log_inv] at s
      have : u ^ 2 / (1 - 2 * u) ≤ u ^ 2 / (1 - 2 * L) := by gcongr
      have e : ((1 - 2 * u)⁻¹ - (1 - 2 * u)) / 2 = 2 * (u + u ^ 2 / (1 - 2 * u)) := by field_simp; ring
      linarith
    · have s := le_log_one_add_of_nonneg (show 0 ≤ -2 * u by linarith)
      have : u ^ 2 ≤ u ^ 2 / (1 - 2 * L) := le_div_self (sq_nonneg u) E0 (by linarith)
      have e : -2 * u - 2 * u ^ 2 ≤ 2 * (-2 * u) / (-2 * u + 2) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith [mul_nonneg (sq_nonneg u) (neg_nonneg.2 p)]
      rw [show 1 + -2 * u = 1 - 2 * u by ring] at s
      linarith
  rw [← exp_log (inv_pos.2 (sqrt_pos.2 D0)), log_inv, log_sqrt D0.le]
  exact exp_le_exp.2 (by linarith)

theorem quadratic : Quadratic := fun n M L hM hL h0 h1 => by
  obtain ⟨e, μ, he, pars, form, tr, sq', -⟩ := Common.Subgaussian.diagonal (fun i j => M i j) (L := ∑ i, ∑ j, |M i j|)
    (fun i => single_le_sum (f := fun i => ∑ j, |M i j|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
    fun j => sum_le_sum fun i _ => single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _) (mem_univ j)
  have eq (x : Fin n → ℝ) : x ⬝ᵥ M *ᵥ x = ∑ k, μ k * (∑ i, e k i * x i) ^ 2 := by
    rw [← form]
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have le (k) : μ k ≤ L := by
    have := hL (e k)
    rw [eq, dotProduct, he, if_pos rfl, mul_one, sum_eq_single k (fun l _ ne => by rw [he, if_neg ne]; ring) (by simp), he, if_pos rfl] at this
    simpa using this
  have fr : ∑ i, ∑ j, M i j ^ 2 = (M * M).trace := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [sq]; congr 1; exact congrFun (congrFun hM j) i
  simp only [eq]
  rw [lintegral_turn e pars (F := fun y => .ofReal (exp (∑ k, μ k * y k ^ 2))) (by fun_prop)]
  simp only [exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  rw [Check.lintegral_pi_prod _ (f := fun k y => .ofReal (exp (μ k * y ^ 2))) fun _ => by fun_prop]
  simp only [lintegral_square ((mul_le_mul_of_nonneg_left (le _) zero_le_two).trans_lt h1)]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ((prod_le_prod₀ (fun _ _ => by positivity) fun k _ => inv_sqrt_le (le k) h0 h1).trans ?_)
  rw [← exp_sum, sum_add_distrib, ← sum_div, tr, ← fr]
  exact exp_le_exp.2 (add_le_add le_rfl (div_le_div_of_nonneg_right sq' (by linarith)))
end RimeCapped.Wit
