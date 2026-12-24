import Common.Laws
import Shared.Gauss.Hints.HintRing
import MoulinMajority.Lines.Model.Functions
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Move
open Finset Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem bits_sum (k : ℕ) (u : ℝ) :
    ∑ b ∈ range (2 ^ k), exp (u * ((b : ℝ) - (2 ^ k - 1) / 2)) ≤ 2 ^ k * exp (u ^ 2 * (4 ^ k - 1) / 24) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hr : range (2 ^ (k + 1)) = range (2 ^ k + 2 ^ k) := by rw [pow_succ, mul_two]
    rw [hr, sum_range_add]
    have e1 : ∀ b ∈ range (2 ^ k), exp (u * ((b : ℝ) - ((2 : ℝ) ^ (k + 1) - 1) / 2)) =
        exp (-(u * 2 ^ k / 2)) * exp (u * ((b : ℝ) - (2 ^ k - 1) / 2)) := fun b _ => by
      rw [← exp_add]; congr 1; ring
    have e2 : ∀ b ∈ range (2 ^ k), exp (u * (((2 ^ k + b : ℕ) : ℝ) - ((2 : ℝ) ^ (k + 1) - 1) / 2)) =
        exp (u * 2 ^ k / 2) * exp (u * ((b : ℝ) - (2 ^ k - 1) / 2)) := fun b _ => by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [sum_congr rfl e1, sum_congr rfl e2, ← mul_sum, ← mul_sum, ← add_mul]
    have c : exp (-(u * 2 ^ k / 2)) + exp (u * 2 ^ k / 2) ≤ 2 * exp ((u * 2 ^ k / 2) ^ 2 / 2) := by
      have := cosh_le_exp_half_sq (u * 2 ^ k / 2); rw [cosh_eq] at this; linarith
    have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc _ ≤ 2 * exp ((u * 2 ^ k / 2) ^ 2 / 2) * (2 ^ k * exp (u ^ 2 * (4 ^ k - 1) / 24)) :=
          mul_le_mul c ih (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)
      _ = _ := by
        rw [mul_mul_mul_comm, ← exp_add, show (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k by ring,
          show (4 : ℝ) ^ (k + 1) = 4 * (2 ^ k) ^ 2 by rw [← h4]; ring, h4]; congr 2; ring
theorem byte_sum (u : ℝ) : ∑ b : Fin 256, exp (u * (((b : ℕ) : ℝ) - 128)) ≤ 256 * exp (-u / 2 + u ^ 2 * 5461.25 / 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun b => exp (u * ((b : ℝ) - 128))) 256]
  have e : ∀ b ∈ range 256, exp (u * ((b : ℝ) - 128)) = exp (-u / 2) * exp (u * ((b : ℝ) - (2 ^ 8 - 1) / 2)) :=
    fun b _ => by rw [← exp_add]; congr 1; ring
  rw [sum_congr rfl e, ← mul_sum]
  have := bits_sum 8 u
  norm_num at this ⊢
  calc _ ≤ exp (-u / 2) * (256 * exp (u ^ 2 * 65535 / 24)) := mul_le_mul_of_nonneg_left this (exp_pos _).le
    _ = _ := by rw [mul_left_comm, ← exp_add]; congr 2; ring
theorem mgf_row {n : ℕ} (s : Fin n → ℤ) (t : ℝ) :
    ∑ r : Fin n → Fin 256, exp (t * ∑ i, (((r i : ℕ) : ℝ) - 128) * s i) ≤
      256 ^ n * exp (t * (-(∑ i, (s i : ℝ)) / 2) + t ^ 2 * (5461.25 * ∑ i, (s i : ℝ) ^ 2) / 2) := by
  calc ∑ r : Fin n → Fin 256, exp (t * ∑ i, (((r i : ℕ) : ℝ) - 128) * s i)
      = ∑ r : Fin n → Fin 256, ∏ i, exp ((t * s i) * (((r i : ℕ) : ℝ) - 128)) := by
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum, exp_sum]; exact prod_congr rfl fun i _ => by ring_nf
    _ = ∏ i, ∑ b : Fin 256, exp ((t * s i) * (((b : ℕ) : ℝ) - 128)) :=
        (Fintype.prod_sum fun (i : Fin n) (b : Fin 256) => exp ((t * s i) * (((b : ℕ) : ℝ) - 128))).symm
    _ ≤ ∏ i, (256 * exp (-(t * s i) / 2 + (t * s i) ^ 2 * 5461.25 / 2)) :=
        prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => (exp_pos _).le) fun i _ => byte_sum _
    _ = _ := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_sum]; congr 2
        have e (i : Fin n) : -(t * s i) / 2 + (t * s i) ^ 2 * 5461.25 / 2 =
            (-t / 2) * s i + (t ^ 2 * 5461.25 / 2) * (s i : ℝ) ^ 2 := by ring
        simp only [e, sum_add_distrib, ← mul_sum]; ring

theorem exp_sq_eq {l : ℝ} (hl : 0 ≤ l) (y : ℝ) :
    ENNReal.ofReal (exp (l * y ^ 2)) = ∫⁻ z, ENNReal.ofReal (exp (√(2 * l) * y * z)) ∂gaussianReal 0 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal _) (ae_of_all _ fun _ => (exp_pos _).le)]
  have := mgf_gaussianReal (p := gaussianReal 0 1) (X := id) (μ := 0) (v := 1) (by simp) (√(2 * l) * y)
  rw [mgf] at this
  simp only [id] at this
  rw [this]; congr 2
  rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
theorem gauss_quad (c : ℝ) {b : ℝ} (hb : b < 1 / 2) :
    ∫⁻ z, ENNReal.ofReal (exp (c * z + b * z ^ 2)) ∂gaussianReal 0 1 =
      ENNReal.ofReal ((1 - 2 * b) ^ (-1 / 2 : ℝ) * exp (c ^ 2 / (2 * (1 - 2 * b)))) := by
  have x0 : 0 < 1 - 2 * b := by linarith
  let v : ℝ≥0 := ⟨(1 - 2 * b)⁻¹, by positivity⟩
  have hv : (v : ℝ) = (1 - 2 * b)⁻¹ := rfl
  have v0 : v ≠ 0 := fun h => (inv_pos.2 x0).ne' (hv ▸ congrArg NNReal.toReal h)
  have key (z : ℝ) : gaussianPDF 0 1 z * ENNReal.ofReal (exp (c * z + b * z ^ 2)) =
      ENNReal.ofReal ((1 - 2 * b) ^ (-1 / 2 : ℝ)) * (gaussianPDF 0 v z * ENNReal.ofReal (exp (c * z))) := by
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..), ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [gaussianPDFReal, hv, NNReal.coe_one]
    have r : (1 - 2 * b) ^ (-1 / 2 : ℝ) = (√(1 - 2 * b))⁻¹ := by rw [sqrt_eq_rpow, ← rpow_neg x0.le]; norm_num
    have s : √(2 * π * (1 - 2 * b)⁻¹) = √(2 * π * 1) * (√(1 - 2 * b))⁻¹ := by
      rw [mul_one, sqrt_mul (by positivity), sqrt_inv]
    have p : 0 < √(1 - 2 * b) := sqrt_pos.2 x0
    have e : exp (-(z - 0) ^ 2 / (2 * 1)) * exp (c * z + b * z ^ 2) =
        exp (-(z - 0) ^ 2 / (2 * (1 - 2 * b)⁻¹)) * exp (c * z) := by
      rw [← exp_add, ← exp_add]; congr 1; field_simp; ring
    rw [r, s, mul_assoc, e]; field_simp
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  simp only [Pi.mul_apply, key]
  rw [lintegral_const_mul _ (by fun_prop)]
  have w := lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 v)
    (g := fun z => ENNReal.ofReal (exp (c * z))) (by fun_prop)
  simp only [Pi.mul_apply] at w
  rw [← w, ← gaussianReal_of_var_ne_zero 0 v0, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_mul_gaussianReal _) (ae_of_all _ fun _ => (exp_pos _).le)]
  have := mgf_gaussianReal (p := gaussianReal 0 v) (X := id) (μ := 0) (v := v) (by simp) c
  rw [mgf] at this
  simp only [id] at this
  rw [this, ← ENNReal.ofReal_mul (by positivity), hv]; congr 3; field_simp; ring
theorem sq_mgf {Ω : Type} [Fintype Ω] (Y : Ω → ℝ) {m v l : ℝ} (hl : 0 ≤ l) (h2 : 2 * l * v < 1)
    (hY : ∀ t, ∑ w, exp (t * Y w) ≤ Fintype.card Ω * exp (t * m + t ^ 2 * v / 2)) :
    ∑ w, exp (l * Y w ^ 2) ≤ Fintype.card Ω * ((1 - 2 * l * v) ^ (-1 / 2 : ℝ) * exp (l * m ^ 2 / (1 - 2 * l * v))) := by
  have x0 : 0 < 1 - 2 * l * v := by linarith
  have r : √(2 * l) ^ 2 = 2 * l := sq_sqrt (by positivity)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le]
  simp only [exp_sq_eq hl]
  rw [← lintegral_finsetSum _ fun _ _ => by fun_prop]
  calc _ ≤ ∫⁻ z, (Fintype.card Ω : ℝ≥0∞) * ENNReal.ofReal (exp (√(2 * l) * m * z + l * v * z ^ 2)) ∂gaussianReal 0 1 :=
        lintegral_mono fun z => by
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (exp_pos _).le, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hY (√(2 * l) * z)
          rw [mul_pow, r, show √(2 * l) * z * m + 2 * l * z ^ 2 * v / 2 = √(2 * l) * m * z + l * v * z ^ 2 by ring] at this
          simpa only [mul_right_comm _ z] using this
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), gauss_quad _ (by linarith), ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, mul_pow, r, show 1 - 2 * (l * v) = 1 - 2 * l * v by ring]
        congr 4; field_simp
end Moulin.Proof.Lines.Chain.Move
