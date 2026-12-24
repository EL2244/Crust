import Glaze.Statement.Comb

/-! # Glaze, lemma 1: Poisson summation for a Gaussian comb -/
noncomputable section
namespace Glaze
open Real Complex

/-- Terms of a Gaussian comb are summable. -/
lemma summable_gauss_comb {L σ2 : ℝ} (hL : 0 < L) (hσ : 0 < σ2) (s : ℝ) :
    Summable fun K : ℤ => Real.exp (-(K * L - s) ^ 2 / (2 * σ2)) := by
  have hT : 0 < L ^ 2 / (2 * π * σ2) := by positivity
  refine (summable_pow_mul_jacobiTheta₂_term_bound (|L * s| / (2 * π * σ2)) hT 0).of_nonneg_of_le
    (fun K => (Real.exp_pos _).le) fun K => ?_
  rw [pow_zero, one_mul, Real.exp_le_exp]
  have h1 : (K : ℝ) * (L * s) ≤ |(K : ℝ)| * |L * s| := by
    rw [← abs_mul]; exact le_abs_self _
  have : -(K * L - s) ^ 2 / (2 * σ2) = -π * (L ^ 2 / (2 * π * σ2) * K ^ 2 - 2 * ((K : ℝ) * (L * s)) / (2 * π * σ2))
      - s ^ 2 / (2 * σ2) := by
    field_simp; ring
  rw [this]
  have h2 : 0 ≤ s ^ 2 / (2 * σ2) := by positivity
  have h3 : -π * (L ^ 2 / (2 * π * σ2) * K ^ 2 - 2 * ((K : ℝ) * (L * s)) / (2 * π * σ2)) ≤
      -π * (L ^ 2 / (2 * π * σ2) * K ^ 2 - 2 * (|L * s| / (2 * π * σ2)) * |(K : ℝ)|) := by
    have hp : 0 < 2 * π * σ2 := by positivity
    have : 2 * ((K : ℝ) * (L * s)) / (2 * π * σ2) ≤ 2 * (|L * s| / (2 * π * σ2)) * |(K : ℝ)| := by
      rw [div_le_iff₀ hp]; field_simp; nlinarith [h1]
    nlinarith [pi_pos]
  push_cast
  linarith

/-- The dual terms are summable. -/
lemma summable_gauss_dual {L σ2 : ℝ} (hL : 0 < L) (hσ : 0 < σ2) :
    Summable fun n : ℤ => Real.exp (-(2 * π * n / L) ^ 2 * σ2 / 2) := by
  have hT : 0 < 2 * π * σ2 / L ^ 2 := by positivity
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hT 0).of_nonneg_of_le
    (fun n => (Real.exp_pos _).le) fun n => ?_
  rw [pow_zero, one_mul, Real.exp_le_exp]
  apply le_of_eq
  field_simp; ring

/-- **Poisson summation** for a Gaussian comb of period `L`:
`Σ_K e^{-(KL - s)²/(2σ²)} = (√(2πσ²)/L) Σ_n e^{-φ_n² σ²/2} e^{-i φ_n s}` with `φ_n = 2πn/L`. -/
lemma poisson_gauss {L σ2 : ℝ} (hL : 0 < L) (hσ : 0 < σ2) (s : ℝ) :
    ((∑' K : ℤ, Real.exp (-(K * L - s) ^ 2 / (2 * σ2)) : ℝ) : ℂ) =
      ((√(2 * π * σ2) / L : ℝ) : ℂ) *
        ∑' n : ℤ, (Real.exp (-(2 * π * n / L) ^ 2 * σ2 / 2) : ℂ) * cexp (-I * (2 * π * n / L : ℝ) * s) := by
  set a : ℝ := L ^ 2 / (2 * π * σ2) with ha
  set b : ℝ := L * s / (2 * π * σ2) with hb
  have hapos : 0 < a := by positivity
  have key := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by rw [ofReal_re]; exact hapos) (b : ℂ)
  have hlhs : ∀ K : ℤ, ((Real.exp (-(K * L - s) ^ 2 / (2 * σ2)) : ℝ) : ℂ) =
      cexp (-π * a * K ^ 2 + 2 * π * b * K) * cexp (-(s ^ 2 / (2 * σ2) : ℝ)) := by
    intro K
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [ha, hb]
    push_cast
    field_simp
    ring
  have hrhs : ∀ n : ℤ, cexp (-π / a * (n + I * b) ^ 2) =
      cexp ((s ^ 2 / (2 * σ2) : ℝ)) *
        ((Real.exp (-(2 * π * n / L) ^ 2 * σ2 / 2) : ℂ) * cexp (-I * (2 * π * n / L : ℝ) * s)) := by
    intro n
    rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [ha, hb]
    push_cast
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hσ' : (σ2 : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have hsqrt : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = ((√(2 * π * σ2) / L : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hapos.le, ← Real.sqrt_eq_rpow]
    rw [ha, Real.sqrt_div (sq_nonneg L), Real.sqrt_sq hL.le]
    push_cast
    have : (√(2 * π * σ2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  rw [ofReal_tsum]
  simp_rw [hlhs]
  rw [tsum_mul_right, key, hsqrt]
  simp_rw [hrhs]
  rw [tsum_mul_left]
  have h1 : cexp ((s ^ 2 / (2 * σ2) : ℝ) : ℂ) * cexp (-((s ^ 2 / (2 * σ2) : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (((√(2 * π * σ2) / L : ℝ) : ℂ) * ∑' n : ℤ, (Real.exp (-(2 * π * n / L) ^ 2 * σ2 / 2) : ℂ) *
    cexp (-I * (2 * π * n / L : ℝ) * s)) * h1

end Glaze
