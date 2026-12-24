import Rime.Proof.Figures.Normal
open Common
noncomputable section
namespace Rime.Constants
open Classical Shared.Games Real MeasureTheory ProbabilityTheory
open Common.Gauss (rho theta)
open scoped ENNReal NNReal

theorem rho_mul {σ τ B : ℝ} (h a y : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (e : B ^ 2 = h ^ 2 * σ ^ 2 + τ ^ 2) :
    rho σ a * rho τ (y - h * a) = rho B y * rho (σ * τ / B) (a - h * σ ^ 2 * y / B ^ 2) := by
  unfold rho
  rw [← exp_add, ← exp_add, div_pow, e]; congr 1
  have : 0 < h ^ 2 * σ ^ 2 + τ ^ 2 := by positivity
  field_simp; ring
theorem theta_near {s : ℝ} (hs : 1.99 ≤ s) (u : ℝ) :
    s * √(2 * π) * (1 - 1 / 2 ^ 111) ≤ theta s u ∧ theta s u ≤ s * √(2 * π) * (1 + 1 / 2 ^ 111) := by
  have d : Gauss.delta 1.99 ≤ 1 / 2 ^ 111 := by
    have h1 := Gauss.pi_sq_gt
    have h2 := Real.log_two_lt_d9
    have := Gauss.delta_le_rpow (s := 1.99) (k := 111) (by norm_num) (by nlinarith) (by nlinarith)
    rwa [Real.rpow_neg (by norm_num), show (111 : ℝ) = (111 : ℕ) by norm_num, Real.rpow_natCast, ← one_div] at this
  have m := Gauss.theta_mem (a := 1.99) (by norm_num) hs u
  have p : 0 < s * √(2 * π) := by have : 0 < s := by linarith
                                  positivity
  constructor
  · exact le_trans (by gcongr) m.1
  · exact m.2.trans (by gcongr)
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
theorem grid_dens (hσ : 0 < σ) (hτ : 0 < τ) (hB : 0 < B) (e : B ^ 2 = h ^ 2 * σ ^ 2 + τ ^ 2) (y : ℝ) :
    ∑' a : ℤ, gauss σ 0 a * .ofReal (dens τ (y - h * a)) = .ofReal (dens B y *
      (theta (σ * τ / B) (h * σ ^ 2 * y / B ^ 2) / (σ * τ / B * √(2 * π)) / (theta σ 0 / (σ * √(2 * π))))) := by
  have t := Gauss.theta_pos hσ 0
  have r := Gauss.rho_pos B y
  have : ∀ a : ℤ, gauss σ 0 a * .ofReal (dens τ (y - h * a)) =
      .ofReal (rho B y / (theta σ 0 * (τ * √(2 * π))) * rho (σ * τ / B) (a - h * σ ^ 2 * y / B ^ 2)) := fun a => by
    rw [Gauss.gauss_apply hσ.ne', ← ENNReal.ofReal_mul (div_pos (Gauss.rho_pos _ _) t).le, dens, sub_zero,
      div_mul_div_comm, rho_mul h a y hσ hτ e]; congr 1; ring
  simp only [this]
  rw [tsum_rho (by positivity) (by positivity), dens]; congr 1; field_simp
theorem grid_mean (hσ : 1.99 ≤ σ) (hτ : 0 < τ) (hB : 0 < B) (e : B ^ 2 = h ^ 2 * σ ^ 2 + τ ^ 2) (h' : 1.99 ≤ σ * τ / B)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    avg (gauss σ 0) (fun a => nv τ fun u => f (h * a + u)) ≤ .ofReal (1 + 1 / 2 ^ 109) * nv B f ∧
    .ofReal (1 - 1 / 2 ^ 109) * nv B f ≤ avg (gauss σ 0) (fun a => nv τ fun u => f (h * a + u)) := by
  have p : 0 < σ := by linarith
  have key : ∀ c, let r := theta (σ * τ / B) c / (σ * τ / B * √(2 * π)) / (theta σ 0 / (σ * √(2 * π)))
      1 - 1 / 2 ^ 109 ≤ r ∧ r ≤ 1 + 1 / 2 ^ 109 := fun c => by
    obtain ⟨a1, a2⟩ := theta_near h' c
    obtain ⟨b1, b2⟩ := theta_near hσ 0
    have q1 : 0 < σ * τ / B * √(2 * π) := by positivity
    have q2 : 0 < σ * √(2 * π) := by positivity
    rw [← le_div_iff₀' q1] at a1; rw [← div_le_iff₀' q1] at a2
    rw [← le_div_iff₀' q2] at b1; rw [← div_le_iff₀' q2] at b2
    have q : 0 < theta σ 0 / (σ * √(2 * π)) := div_pos (Gauss.theta_pos p 0) q2
    exact ⟨(le_div_iff₀ q).2 (by nlinarith), (div_le_iff₀ q).2 (by nlinarith)⟩
  refine ⟨mix_le _ (fun a : ℤ => h * a) hτ hB hf fun y => ?_, le_mix _ (fun a : ℤ => h * a) hτ hB hf fun y => ?_⟩
  · rw [grid_dens p hτ hB e, ← ENNReal.ofReal_mul (by norm_num), mul_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (key _).2 (dens_pos hB y).le)
  · rw [grid_dens p hτ hB e, ← ENNReal.ofReal_mul (by norm_num), mul_comm (dens B y)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (key _).1 (dens_pos hB y).le)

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
theorem round_le (hτ : 0 < τ) (hσ : 1.99 ≤ σ) (e : σ ^ 2 = τ ^ 2 + 2 ^ 2) (g : ℤ → ℝ≥0∞) :
    .ofReal (1 - 1 / 2 ^ 109) * nv τ (fun x => avg (gauss 2 x) g) ≤ avg (gauss σ 0) g := by
  have p : 0 < σ := by linarith
  have m : ∀ k : ℤ, Measurable fun x => ENNReal.ofReal (dens 2 (k - x)) := fun k =>
    ((measurable_dens 2).comp (by fun_prop)).ennreal_ofReal
  have a : ∀ x, avg (gauss 2 x) g ≤ ∑' k : ℤ, .ofReal (1 + 1 / 2 ^ 110) * g k * .ofReal (dens 2 (k - x)) := fun x =>
    ENNReal.tsum_le_tsum fun k => by
      rw [mul_right_comm, ← ENNReal.ofReal_mul (by norm_num), Gauss.gauss_apply two_ne_zero]
      gcongr
      have := (theta_near (s := 2) (by norm_num) x).1
      have q : 0 < 2 * √(2 * π) := by positivity
      rw [dens, ← mul_div_assoc, div_le_div_iff₀ (Gauss.theta_pos two_pos x) q]
      have := Gauss.rho_pos 2 (k - x)
      nlinarith [mul_pos q this]
  refine le_trans (mul_le_mul_right (nv_mono τ a) _) ?_
  rw [nv, lintegral_tsum (f := fun (k : ℤ) z => ENNReal.ofReal (1 + 1 / 2 ^ 110) * g k * .ofReal (dens 2 (k - τ * z)))
    fun k => (((m k).const_mul _).comp (measurable_const_mul τ)).aemeasurable, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  have := nv_mul τ (.ofReal (1 + 1 / 2 ^ 110) * g k) (m k)
  rw [nv] at this
  rw [this, dens_conv hτ two_pos p e, mul_right_comm (ENNReal.ofReal _), ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), Gauss.gauss_apply p.ne', sub_zero]
  gcongr
  have := (theta_near hσ 0).2
  have q : 0 < σ * √(2 * π) := by positivity
  rw [dens, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ q (Gauss.theta_pos p 0)]
  have := Gauss.rho_pos σ k
  nlinarith [mul_pos q this]
theorem gauss_exp (hσ : 0 < σ) (u a s : ℝ) : avg (gauss σ u) (fun k => .ofReal (exp (a - s * k))) =
    .ofReal (exp (a - s * u + s ^ 2 * σ ^ 2 / 2) * (theta σ (u - s * σ ^ 2) / theta σ u)) := by
  have t := Gauss.theta_pos hσ u
  have : ∀ k : ℤ, gauss σ u k * .ofReal (exp (a - s * k)) =
      .ofReal (exp (a - s * u + s ^ 2 * σ ^ 2 / 2) / theta σ u * rho σ (k - (u - s * σ ^ 2))) := fun k => by
    rw [Gauss.gauss_apply hσ.ne', ← ENNReal.ofReal_mul (div_pos (Gauss.rho_pos _ _) t).le, div_mul_eq_mul_div,
      div_mul_eq_mul_div, rho, rho, ← exp_add, ← exp_add]
    congr 3; field_simp; ring
  simp only [avg, this]
  rw [tsum_rho hσ (by positivity)]; congr 1; ring
theorem theta_ratio (hσ : 1.99 ≤ σ) (u u' : ℝ) :
    1 - 1 / 2 ^ 109 ≤ theta σ u / theta σ u' ∧ theta σ u / theta σ u' ≤ 1 + 1 / 2 ^ 109 := by
  have p : 0 < σ := by linarith
  obtain ⟨a1, a2⟩ := theta_near hσ u
  obtain ⟨b1, b2⟩ := theta_near hσ u'
  have q : 0 < σ * √(2 * π) := by positivity
  exact ⟨(le_div_iff₀ (Gauss.theta_pos p _)).2 (by nlinarith), (div_le_iff₀ (Gauss.theta_pos p _)).2 (by nlinarith)⟩
end Rime.Constants
