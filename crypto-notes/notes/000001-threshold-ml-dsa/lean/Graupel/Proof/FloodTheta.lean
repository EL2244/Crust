import Common.Tools.GaussTheta
import Graupel.Proof.FloodNear
noncomputable section
namespace Graupel.Proof.Flood
open Classical Finset Common Real
open Common.Gauss (rho theta rho_pos theta_pos gauss_apply)
open Common.Hop (moment)
open scoped ENNReal
variable {a s s₀ k m : ℝ}

theorem eps_pos (s : ℝ) : 0 < eps s := by unfold eps; positivity
theorem eps_anti (h0 : 0 ≤ s₀) (h : s₀ ≤ s) : eps s ≤ eps s₀ := by
  have : s₀ ^ 2 ≤ s ^ 2 := by gcongr
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg π)])) zero_le_two
theorem eps_small (h : 1 ≤ s) : eps s ≤ 1 / 10 := by
  have := add_one_le_exp (2 * π ^ 2)
  have := Gauss.pi_sq_gt
  refine (eps_anti zero_le_one h).trans ?_
  rw [eps, show -2 * π ^ 2 * 1 ^ 2 = -(2 * π ^ 2) by ring, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  norm_num at *; linarith
theorem eps_le (hk : 0 ≤ k + 1) (h : (k + 1) * 0.6931471808 + m ≤ 19.7392 * s ^ 2) : eps s * (1 + m) ≤ 2 ^ (-k) := by
  have l := log_two_lt_d9
  have e : eps s = exp (log 2 + -2 * π ^ 2 * s ^ 2) := by rw [exp_add, exp_log two_pos, eps]
  calc eps s * (1 + m) ≤ eps s * exp m := by
        gcongr
        · exact (eps_pos s).le
        · linarith [add_one_le_exp m]
    _ ≤ _ := by
        rw [e, ← exp_add, rpow_def_of_pos two_pos]
        exact exp_le_exp.2 (by nlinarith [Gauss.pi_sq_gt, sq_nonneg s])
theorem two_sub (k : ℝ) (j : ℕ) : (2 : ℝ) ^ (-(k + j)) = 2 ^ (-k) / 2 ^ j := by
  rw [neg_add, rpow_add two_pos, rpow_neg zero_le_two (j : ℝ), rpow_natCast, div_eq_mul_inv]
theorem two_small (j : ℕ) (h : j ≤ k) : (2 : ℝ) ^ (-k) ≤ 1 / 2 ^ j := by
  rw [one_div, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
def lam (s : ℝ) : ℝ := eps s * (1 + 2 * eps s)
theorem lam_pos (s : ℝ) : 0 < lam s := by have := eps_pos s; unfold lam; positivity
theorem theta_log (h1 : 1 ≤ s₀) (h : s₀ ≤ s) (u : ℝ) : ∃ t, |t| ≤ lam s₀ ∧ theta s u = s * √(2 * π) * exp t := by
  have s0 : 0 < s := by linarith
  have S : 0 < s * √(2 * π) := by positivity
  have T := theta_pos s0 u
  obtain ⟨l, r⟩ := Gauss.theta_mem (a := s₀) (by linarith) h u
  have e0 := eps_pos s₀
  have e1 := eps_small h1
  have d0 := Gauss.delta_nonneg s₀
  have d : Gauss.delta s₀ * (1 - eps s₀ / 2) ≤ eps s₀ := by
    have := Gauss.delta_le_geom (s := s₀) (by linarith)
    rw [show exp (-2 * π ^ 2 * s₀ ^ 2) = eps s₀ / 2 by rw [eps]; ring, ← div_eq_mul_inv, ← mul_div_assoc,
      le_div_iff₀ (by linarith)] at this
    linarith
  have d1 : Gauss.delta s₀ * (1 + lam s₀) ≤ lam s₀ := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 1 - eps s₀ / 2 by linarith)
    have := mul_le_mul_of_nonneg_right d (show 0 ≤ 1 + lam s₀ by linarith [lam_pos s₀])
    unfold lam at this ⊢; nlinarith [mul_pos e0 e0, mul_pos e0 (mul_pos e0 e0)]
  have L := lam_pos s₀
  refine ⟨log (theta s u / (s * √(2 * π))), abs_le.2 ⟨?_, ?_⟩, by rw [exp_log (by positivity)]; field_simp⟩
  · rw [le_log_iff_exp_le (by positivity), le_div_iff₀' S]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ S.le) l
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have := add_one_le_exp (lam s₀)
    nlinarith
  · rw [log_le_iff_le_exp (by positivity), div_le_iff₀' S]
    refine r.trans (mul_le_mul_of_nonneg_left ?_ S.le)
    nlinarith [add_one_le_exp (lam s₀), mul_nonneg d0 L.le]
theorem tsum_rho (hs : 0 < s) {K : ℝ} (hK : 0 ≤ K) (u : ℝ) :
    ∑' j : ℤ, ENNReal.ofReal (K * rho s (j - u)) = .ofReal (K * theta s u) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hK (rho_pos _ _).le)
    ((Gauss.summable_rho hs u).mul_left K), tsum_mul_left]; rfl
theorem moment_gauss (hs : 0 < s) (a c x : ℝ) : moment a (gauss s (c + x)) (gauss s c) 1 =
    .ofReal (exp (a * (a - 1) * x ^ 2 / (2 * s ^ 2)) / (theta s (c + x) ^ a * theta s c ^ (1 - a)) * theta s (c + a * x)) := by
  have t1 := theta_pos hs (c + x)
  have t2 := theta_pos hs c
  rw [← tsum_rho hs (by positivity)]
  refine tsum_congr fun y => ?_
  have r1 := rho_pos s (y - (c + x))
  have r2 := rho_pos s (y - c)
  rw [gauss_apply hs.ne', gauss_apply hs.ne', Pi.one_apply, mul_one, ENNReal.ofReal_rpow_of_pos (by positivity),
    ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), div_rpow r1.le t1.le,
    div_rpow r2.le t2.le, div_mul_div_comm, div_mul_eq_mul_div]
  unfold rho; rw [← exp_mul, ← exp_mul, ← exp_add, ← exp_add]; congr 3; field_simp; ring
theorem moment_logs (hs : 0 < s) {c x t₁ t₂ t₃ : ℝ} (e₁ : theta s (c + a * x) = s * √(2 * π) * exp t₁)
    (e₂ : theta s (c + x) = s * √(2 * π) * exp t₂) (e₃ : theta s c = s * √(2 * π) * exp t₃) :
    moment a (gauss s (c + x)) (gauss s c) 1 = Hop.Moment.ex (a * (a - 1) * x ^ 2 / (2 * s ^ 2) + t₁ - a * t₂ + (a - 1) * t₃) := by
  have S : 0 < s * √(2 * π) := by positivity
  rw [moment_gauss hs, e₁, e₂, e₃, mul_rpow S.le (exp_pos _).le, mul_rpow S.le (exp_pos _).le, mul_mul_mul_comm,
    ← rpow_add S, show a + (1 - a) = 1 by ring, rpow_one, ← exp_mul, ← exp_mul, ← exp_add, div_mul_eq_mul_div,
    mul_left_comm, mul_div_mul_left _ _ S.ne', ← exp_add, ← exp_sub]
  congr 2; ring
theorem shift_one (ha : 1 < a) (h1 : 1 ≤ s₀) (h : s₀ ≤ s) (c x : ℝ) :
    Div a (gauss s (c + x)) (gauss s c) (a * x ^ 2 / (2 * s₀ ^ 2) + edge a s₀) := by
  obtain ⟨t₁, b₁, e₁⟩ := theta_log h1 h (c + a * x)
  obtain ⟨t₂, b₂, e₂⟩ := theta_log h1 h (c + x)
  obtain ⟨t₃, b₃, e₃⟩ := theta_log h1 h c
  have a1 : 0 < a - 1 := by linarith
  refine (moment_logs (by linarith) e₁ e₂ e₃).trans_le (ex_mono ?_)
  have q : a * (a - 1) * x ^ 2 / (2 * s ^ 2) ≤ a * (a - 1) * x ^ 2 / (2 * s₀ ^ 2) := by
    have : 0 < a := by linarith
    gcongr
  have e : (a - 1) * (a * x ^ 2 / (2 * s₀ ^ 2) + edge a s₀) = a * (a - 1) * x ^ 2 / (2 * s₀ ^ 2) + 2 * a * lam s₀ := by
    unfold edge lam; field_simp
  nlinarith [abs_le.1 b₁, abs_le.1 b₂, abs_le.1 b₃]
theorem edge_anti (ha : 1 < a) (h0 : 0 ≤ s₀) (h : s₀ ≤ s) : edge a s ≤ edge a s₀ := by
  have := eps_anti h0 h; have := eps_pos s; have := eps_pos s₀; have : 0 < a - 1 := by linarith
  unfold edge; gcongr

theorem rho_mul {σ τ B : ℝ} (h j y : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (e : B ^ 2 = h ^ 2 * σ ^ 2 + τ ^ 2) :
    rho σ j * rho τ (y - h * j) = rho B y * rho (σ * τ / B) (j - h * σ ^ 2 * y / B ^ 2) := by
  unfold rho
  rw [← exp_add, ← exp_add, div_pow, e]; congr 1
  have : 0 < h ^ 2 * σ ^ 2 + τ ^ 2 := by positivity
  field_simp; ring
theorem mix_band {σ τ B h s₁ s₂ s₃ s₄ : ℝ} (c X : ℝ) (e : B ^ 2 = h ^ 2 * σ ^ 2 + τ ^ 2) (o₁ : 1 ≤ s₁) (l₁ : s₁ ≤ σ)
    (o₂ : 1 ≤ s₂) (l₂ : s₂ ≤ τ) (o₃ : 1 ≤ s₃) (l₃ : s₃ ≤ B) (o₄ : 1 ≤ s₄) (l₄ : s₄ ≤ σ * τ / B) :
    Band (lam s₁ + lam s₂ + lam s₃ + lam s₄) ((gauss σ c).bind fun j => gauss τ (X + h * j)) (gauss B (X + h * c)) := by
  intro y
  have pσ : 0 < σ := by linarith
  have pτ : 0 < τ := by linarith
  have pB : 0 < B := by linarith
  have p' : 0 < σ * τ / B := by linarith
  set c' := c + h * σ ^ 2 * (y - (X + h * c)) / B ^ 2 with hc
  obtain ⟨t₁, b₁, e₁⟩ := theta_log o₁ l₁ c
  obtain ⟨t₃, b₃, e₃⟩ := theta_log o₃ l₃ (X + h * c)
  obtain ⟨t₄, b₄, e₄⟩ := theta_log o₄ l₄ c'
  have r := rho_pos B (y - (X + h * c))
  have T := theta_pos pσ c
  set K := rho B (y - (X + h * c)) / (theta σ c * (τ * √(2 * π))) with hK
  have K0 : 0 < K := by positivity
  have term (j : ℤ) : ∃ t, |t| ≤ lam s₂ ∧
      gauss σ c j * gauss τ (X + h * j) y = .ofReal (exp (-t) * K * rho (σ * τ / B) (j - c')) := by
    obtain ⟨t, b, et⟩ := theta_log o₂ l₂ (X + h * j)
    refine ⟨t, b, ?_⟩
    have := rho_mul h (j - c) (y - (X + h * c)) pσ pτ e
    rw [show y - (X + h * c) - h * (j - c) = y - (X + h * j) by ring, sub_sub, ← hc] at this
    rw [gauss_apply pσ.ne', gauss_apply pτ.ne', ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) T).le, div_mul_div_comm, this,
      et, hK, exp_neg]
    congr 1; field_simp
  have key (v : ℝ) : exp v * K * theta (σ * τ / B) c' =
      exp (v + t₄ - t₁ + t₃) * (rho B (y - (X + h * c)) / theta B (X + h * c)) := by
    rw [hK, e₁, e₃, e₄, exp_add, exp_sub, exp_add]; field_simp
  have q := (div_pos r (theta_pos pB (X + h * c))).le
  rw [PMF.bind_apply, gauss_apply pB.ne', ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le]
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((tsum_rho p' (K := exp (-lam s₂) * K) (by positivity) c').ge.trans
      (ENNReal.tsum_le_tsum fun j => ?_))
    · rw [key]; gcongr; linarith [abs_le.1 b₁, abs_le.1 b₃, abs_le.1 b₄]
    · obtain ⟨t, b, et⟩ := term j
      have := rho_pos (σ * τ / B) (j - c')
      rw [et]; gcongr; exact (abs_le.1 b).2
  · refine (ENNReal.tsum_le_tsum fun j => ?_).trans ((tsum_rho p' (K := exp (lam s₂) * K) (by positivity) c').le.trans
      (ENNReal.ofReal_le_ofReal ?_))
    · obtain ⟨t, b, et⟩ := term j
      have := rho_pos (σ * τ / B) (j - c')
      rw [et]; gcongr; linarith [(abs_le.1 b).1]
    · rw [key]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith [abs_le.1 b₁, abs_le.1 b₃, abs_le.1 b₄])) q
end Graupel.Proof.Flood
