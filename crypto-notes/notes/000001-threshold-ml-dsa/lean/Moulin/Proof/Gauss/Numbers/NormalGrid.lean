import Moulin.Proof.Gauss.Numbers.Normal
open Common
noncomputable section
namespace Shared.Gauss.Numbers
open Classical Real MeasureTheory ProbabilityTheory
open Common.Gauss (rho theta)
open scoped ENNReal NNReal

theorem rho_mul {σ τ B : ℝ} (h a y : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (e : B ^ 2 = h ^ 2 * σ ^ 2 + τ ^ 2) :
    rho σ a * rho τ (y - h * a) = rho B y * rho (σ * τ / B) (a - h * σ ^ 2 * y / B ^ 2) := by
  unfold rho
  rw [← exp_add, ← exp_add, div_pow, e]; congr 1
  have : 0 < h ^ 2 * σ ^ 2 + τ ^ 2 := by positivity
  field_simp; ring
theorem theta_le_zero {s : ℝ} (hs : 0 < s) (u : ℝ) : theta s u ≤ theta s 0 := by
  set F : ℝ → ℤ → ℂ := fun u n =>
    Complex.exp (-π * ((2 * π * s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * u) * n) with hF
  have hn : ∀ u (n : ℤ), ‖F u n‖ = rexp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) := by
    intro u n
    simp only [hF, Complex.norm_exp]
    congr 1
    have : (-(π : ℂ) * ((2 * π * s ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * π * (Complex.I * u) * n)
        = ((-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * π * u * n : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have sm : Summable fun n : ℤ => rexp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) := by
    refine (Gauss.summable_rho (s := 1 / (2 * π * s)) (by positivity) 0).congr fun n => ?_
    unfold rho; congr 1; field_simp; ring
  have z : (theta s 0 : ℂ) = ((s * √(2 * π) * ∑' n : ℤ, rexp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [Gauss.theta_poisson hs 0, Complex.ofReal_mul _ (tsum _), Complex.ofReal_tsum]
    congr 1; refine tsum_congr fun n => ?_
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [Complex.ofReal_injective z]
  calc theta s u ≤ ‖(theta s u : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
    _ = s * √(2 * π) * ‖∑' n, F u n‖ := by
      rw [Gauss.theta_poisson hs u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ _ := by gcongr; exact tsum_of_norm_bounded sm.hasSum fun n => (hn u n).le
theorem tsum_rho {s : ℝ} (hs : 0 < s) {K : ℝ} (hK : 0 ≤ K) (u : ℝ) :
    ∑' a : ℤ, ENNReal.ofReal (K * rho s (a - u)) = .ofReal (K * theta s u) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg hK (Gauss.rho_pos _ _).le)
    ((Gauss.summable_rho hs u).mul_left K), tsum_mul_left]; rfl

variable {σ τ B h : ℝ}

theorem dens_one (hB : 0 < B) (c : ℝ) : ∫⁻ y, ENNReal.ofReal (dens B (y - c)) = 1 := by
  simpa [nv_const] using (nv_shift hB c (f := fun _ => 1) measurable_const).symm
theorem dens_conv {r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hB : 0 < B) (e : B ^ 2 = τ ^ 2 + r ^ 2) (k : ℝ) :
    nv τ (fun x => .ofReal (dens r (k - x))) = .ofReal (dens B k) := by
  rw [nv_dens hτ (f := fun x => .ofReal (dens r (k - x))) ((measurable_dens r).comp (by fun_prop)).ennreal_ofReal]
  have : ∀ x, ENNReal.ofReal (dens τ x) * .ofReal (dens r (k - x)) =
      .ofReal (dens B k) * .ofReal (dens (τ * r / B) (x - 1 * τ ^ 2 * k / B ^ 2)) := fun x => by
    rw [← ENNReal.ofReal_mul (dens_pos hτ _).le, ← ENNReal.ofReal_mul (dens_pos hB _).le, dens, dens, dens, dens,
      div_mul_div_comm, div_mul_div_comm, ← rho_mul 1 x k hτ hr (by rw [e]; ring), one_mul]
    congr 2; field_simp
  simp only [this]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, dens_one (by positivity), mul_one]
end Shared.Gauss.Numbers
