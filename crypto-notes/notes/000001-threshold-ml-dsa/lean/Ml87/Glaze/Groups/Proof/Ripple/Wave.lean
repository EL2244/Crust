import Ml87.Glaze.Groups.Proof.Ripple.Gauss
-- A copy of `Ml87.Glaze.Joined.Proof.Ripple.Wave` for keys on small groups.
/-! # The characteristic function of a quadratic score -/
noncomputable section
namespace Glaze.Game.Joined.Rip
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix


/-- One coordinate. -/
theorem norm_integral_quad (τ φ k μ : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖∫ x, Complex.exp (((φ * (-(k * x) - τ / 2 * x ^ 2) : ℝ) : ℂ) * Complex.I) ∂gaussianReal μ v.toNNReal‖ =
      pre ((φ * τ) ^ 2) v * fall φ ((φ * τ) ^ 2) v (k + τ * μ) := by
  set b : ℂ := ⟨-1 / (2 * v), -(φ * τ / 2)⟩ with hb
  set c : ℂ := ⟨μ / v, -(φ * k)⟩ with hc
  set d : ℂ := ⟨-μ ^ 2 / (2 * v), 0⟩ with hd
  have e (x : ℝ) : gaussianPDFReal μ v.toNNReal x • Complex.exp (((φ * (-(k * x) - τ / 2 * x ^ 2) : ℝ) : ℂ) * Complex.I) =
      ((√(2 * π * v))⁻¹ : ℝ) * Complex.exp (b * x ^ 2 + c * x + d) := by
    rw [gaussianPDFReal, Real.coe_toNNReal _ hv.le, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    apply Complex.ext <;> simp only [hb, hc, hd, ← Complex.ofReal_pow, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] <;> field_simp <;> ring
  have re : b.re < 0 := by show -1 / (2 * v) < 0; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have D0 : 0 < 1 + (φ * τ) ^ 2 * v ^ 2 := by positivity
  have nb : Complex.normSq b = (1 + (φ * τ) ^ 2 * v ^ 2) / (2 * v) ^ 2 := by rw [hb, Complex.normSq_mk]; field_simp
  have nb' : ‖b‖ = √(1 + (φ * τ) ^ 2 * v ^ 2) / (2 * v) := by
    rw [Complex.norm_def, nb, sqrt_div D0.le, sqrt_sq (by positivity)]
  rw [integral_gaussianReal_eq_integral_smul (by simpa using hv)]
  simp only [e]
  rw [integral_const_mul, integral_cexp_quadratic re, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real, ← sqrt_eq_rpow, norm_div, norm_neg, nb', Complex.norm_real, ← mul_assoc, pre, fall]
  congr 1
  · have s := sqrt_pos.2 D0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg pi_pos.le, show π / (√(1 + (φ * τ) ^ 2 * v ^ 2) / (2 * v)) = 2 * π * v / √(1 + (φ * τ) ^ 2 * v ^ 2) by field_simp,
      sqrt_div (by positivity), ← mul_div_assoc, inv_mul_cancel₀ (by positivity), one_div]
  · congr 1
    rw [Complex.sub_re, Complex.div_re, map_mul, nb]
    simp [hb, hc, hd, sq, Complex.normSq_ofNat]
    field_simp; ring
theorem measurable_quad {n : ℕ} (a τ : ℝ) (k : Fin n → ℝ) : Measurable (quad a τ k) := by unfold quad; fun_prop
/-- **Lemma W2 (a)** of proofs/glaze-shaped.md, for independent normal coordinates. -/
theorem norm_charFun_quad {n : ℕ} (a τ φ : ℝ) (k μ v : Fin n → ℝ) (hv : ∀ j, 0 < v j) :
    ‖charFun ((Measure.pi fun j => gaussianReal (μ j) (v j).toNNReal).map (quad a τ k)) φ‖ ≤
      ∏ j, pre ((φ * τ) ^ 2) (v j) * fall φ ((φ * τ) ^ 2) (v j) (k j + τ * μ j) := by
  rw [charFun_apply_real, integral_map (measurable_quad ..).aemeasurable (by fun_prop)]
  have e (x : Fin n → ℝ) : Complex.exp (φ * (quad a τ k x : ℝ) * Complex.I) =
      Complex.exp (((φ * a : ℝ) : ℂ) * Complex.I) * ∏ j, Complex.exp (((φ * (-(k j * x j) - τ / 2 * x j ^ 2) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_sum, ← Complex.exp_add, ← sum_mul, ← add_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add, ← Complex.ofReal_mul]
    congr 3
    simp only [quad, ← mul_sum, sum_sub_distrib, sum_neg_distrib]; ring
  simp only [e]
  rw [integral_const_mul, integral_fintype_prod_eq_prod fun j (x : ℝ) => Complex.exp (((φ * (-(k j * x) - τ / 2 * x ^ 2) : ℝ) : ℂ) * Complex.I),
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
  exact le_of_eq (prod_congr rfl fun j _ => norm_integral_quad τ φ (k j) (μ j) (hv j))
/-- A standard normal vector under the weight of the widening is narrower. -/
theorem lintegral_scaled {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {G : Vec n → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ g, .ofReal (exp (-(t * ‖g‖ ^ 2 / 2) + n / 2 * log (1 + t))) * G (√(1 + t) • g) ∂stdGaussian (Vec n) = ∫⁻ g, G g ∂stdGaussian (Vec n) := by
  have p : 0 < 1 + t := by linarith
  have r := sqrt_pos.2 p
  have m : Measurable fun x : Fin n → ℝ => G (√(1 + t) • WithLp.toLp 2 x) := hG.comp (by fun_prop)
  have one : (gaussianReal 0 (1 + t)⁻¹.toNNReal).map (√(1 + t) * ·) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1; ext
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), NNReal.coe_mk, sq_sqrt p.le, mul_inv_cancel₀ p.ne', NNReal.coe_one]
  have all : (Measure.pi fun _ : Fin n => gaussianReal 0 (1 + t)⁻¹.toNNReal).map (fun x i => √(1 + t) * x i) = Measure.pi fun _ => gaussianReal 0 1 := by
    rw [Measure.pi_map_pi fun _ => by fun_prop]; simp only [one]
  have e := lintegral_pi_density (fun _ : Fin n => gaussianReal 0 1) _ (fun j => by fun_prop) (fun j => gaussian_density 0 (inv_pos.2 p)) m
  conv_rhs => rw [← map_pi_eq_stdGaussian, ← all, Measure.map_map (by fun_prop) (by fun_prop), lintegral_map hG (by fun_prop)]
  have m' : Measurable fun g : Vec n => ENNReal.ofReal (exp (-(t * ‖g‖ ^ 2 / 2) + n / 2 * log (1 + t))) * G (√(1 + t) • g) :=
    Measurable.mul (by fun_prop) (hG.comp (by fun_prop))
  rw [← map_pi_eq_stdGaussian, lintegral_map m' (by fun_prop)]
  refine .trans (lintegral_congr fun x => ?_) e.symm
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity, prod_mul_distrib, prod_const, ← exp_sum, card_univ, Fintype.card_fin, sqrt_inv, inv_inv, exp_add, mul_comm (exp _),
    EuclideanSpace.real_norm_sq_eq, show (n : ℝ) / 2 * log (1 + t) = n * log √(1 + t) by rw [log_sqrt p.le]; ring, exp_nat_mul, exp_log r]
  congr 4
  simp only [mul_sum, sum_div, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by field_simp; ring
/-- The weight of the widened score makes `√(1 + t) g + k` standard normal. -/
theorem lintegral_widened {t : ℝ} (ht : 0 ≤ t) (k : Vec 257) {G : Vec 257 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ g, .ofReal (exp (-Inner.inner ℝ k (√(1 + t) • g) - ‖k‖ ^ 2 / 2 - t * ‖g‖ ^ 2 / 2 + 257 / 2 * log (1 + t))) * G (√(1 + t) • g + k) ∂stdGaussian (Vec 257) =
      ∫⁻ n, G n ∂stdGaussian (Vec 257) := by
  have s := shift_std k (F := fun g => G (g + k)) (hG.comp (by fun_prop))
  simp only [sub_add_cancel] at s
  have m : Measurable fun g : Vec 257 => ENNReal.ofReal (exp (-Inner.inner ℝ g k - ‖k‖ ^ 2 / 2)) * G (g + k) := Measurable.mul (by fun_prop) (hG.comp (by fun_prop))
  rw [← s, ← lintegral_scaled ht m]
  refine lintegral_congr fun g => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, real_inner_comm]
  congr 3; push_cast; ring

end Glaze.Game.Joined.Rip
