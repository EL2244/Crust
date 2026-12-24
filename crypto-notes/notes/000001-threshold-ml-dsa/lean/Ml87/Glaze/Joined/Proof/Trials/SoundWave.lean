import Ml87.Glaze.Common.Tools.GaussTail
import Ml87.Glaze.Common.Tools.Ratio
import Mathlib.Analysis.SumIntegralComparisons
-- A copy of `Glaze.Joined.Proof.Trials.SoundWave` at the constants of ML-DSA-87.
/-! # Waves under discrete Gaussians, by Poisson summation -/
noncomputable section
namespace Glaze.Game.Joined.Trials
open Common hiding Vec
open Common.Gauss Classical Real
open Finset hiding image
open scoped ENNReal
variable {s s' : ℝ}

/-- The normalising sum against the integral. -/
theorem theta_le_add (hs : 0 < s) (u : ℝ) : theta s u ≤ 1 + s * √(2 * π) := by
  have hb : 0 < 1 / (2 * s ^ 2) := by positivity
  have e (x : ℝ) : rho s x = exp (-(1 / (2 * s ^ 2)) * x ^ 2) := by rw [rho]; congr 1; ring
  have h := AntitoneOn.tsum_add_one_le_integral (f := fun x : ℝ => exp (-(1 / (2 * s ^ 2)) * x ^ 2))
    (fun a (ha : 0 ≤ a) b _ hab => exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hb.le]))
    (integrable_exp_neg_mul_sq hb).integrableOn fun _ _ => (exp_pos _).le
  rw [integral_gaussian_Ioi, show π / (1 / (2 * s ^ 2)) = s ^ 2 * (2 * π) by field_simp, sqrt_mul (sq_nonneg s), sqrt_sq hs.le] at h
  have S := summable_rho hs 0
  have a (n : ℕ) : rho s ((((n : ℤ) + 1 : ℤ) : ℝ) - 0) = exp (-(1 / (2 * s ^ 2)) * ((n + 1 : ℕ) : ℝ) ^ 2) := by rw [e]; push_cast; rw [sub_zero]
  have b (n : ℕ) : rho s (((-((n : ℤ) + 1) : ℤ) : ℝ) - 0) = exp (-(1 / (2 * s ^ 2)) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [e]; push_cast; rw [sub_zero, neg_sq]
  refine (theta_le_zero hs u).trans ?_
  rw [theta, tsum_of_add_one_of_neg_add_one (f := fun j : ℤ => rho s (j - 0)) (S.comp_injective fun _ _ h => by simpa using h)
    (S.comp_injective fun _ _ h => by simpa using h)]
  simp only [a, b]
  rw [show rho s (((0 : ℤ) : ℝ) - 0) = 1 by simp [rho]]
  linarith
theorem rho_le_theta (hs : 0 < s) (u : ℝ) : rho s u ≤ theta s u := by
  have := (summable_rho hs u).le_tsum 0 fun _ _ => (rho_pos ..).le
  rwa [Int.cast_zero, zero_sub, rho_neg] at this
theorem rho_anti (s : ℝ) {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) : rho s y ≤ rho s x :=
  exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg h) (by positivity))

/-- Poisson summation in real form, for dual widths. -/
theorem wave (hs : 0 < s') (h : 2 * π * s * s' = 1) (t u : ℝ) :
    s' * √(2 * π) * ∑' n : ℤ, rho s (n - 0) * cos (2 * π * (t * n + u)) = theta s' t * cos (2 * π * u) := by
  have s0 : s ≠ 0 := fun e => by simp [e] at h
  have k := congrArg (fun z => (z * Complex.exp ((2 * π * u : ℝ) * Complex.I)).re) (theta_poisson hs t)
  simp only [mul_assoc ((s' * √(2 * π) : ℝ) : ℂ), Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, ← tsum_mul_right] at k
  have e (n : ℤ) : Complex.exp (-π * ((2 * π * s' ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * t) * n) * Complex.exp ((2 * π * u : ℝ) * Complex.I) =
      (rho s (n - 0) : ℂ) * Complex.exp ((2 * π * (t * n + u) : ℝ) * Complex.I) := by
    have : -((n : ℝ) - 0) ^ 2 / (2 * s ^ 2) = -π * (2 * π * s' ^ 2) * n ^ 2 := by
      rw [eq_inv_of_mul_eq_one_right h]; field_simp; ring
    rw [rho, this, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp only [e] at k
  rw [k, Complex.re_tsum (.of_norm (by simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real] using (summable_rho' s0 0).norm))]
  simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
theorem summable_wave (hs : s ≠ 0) (φ : ℤ → ℝ) : Summable fun n : ℤ => rho s (n - 0) * cos (φ n) :=
  (summable_rho' hs 0).of_norm_bounded fun z => by
    rw [norm_mul, norm_of_nonneg (rho_pos ..).le]; exact mul_le_of_le_one_right (rho_pos ..).le (abs_cos_le_one _)

/-- The characteristic function of the discrete Gaussian whose width is dual to `s`. -/
def chi (s t : ℝ) : ℝ := theta s t / theta s 0
theorem chi_nonneg (hs : 0 < s) (t : ℝ) : 0 ≤ chi s t := (div_pos (theta_pos hs t) (theta_pos hs 0)).le
theorem chi_le_one (hs : 0 < s) (t : ℝ) : chi s t ≤ 1 := (div_le_one (theta_pos hs 0)).2 (theta_le_zero hs t)
theorem mean_wave (hs : 0 < s') (h : 2 * π * s * s' = 1) {A : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ 1) (t u : ℝ) :
    mean (gauss s) (fun z => .ofReal (1 + A * cos (2 * π * (t * z + u)))) = .ofReal (1 + A * chi s' t * cos (2 * π * u)) := by
  have s0 : s ≠ 0 := fun e => by simp [e] at h
  have θ := theta_pos' s0 0
  have pos (z : ℤ) : 0 ≤ 1 + A * cos (2 * π * (t * z + u)) := by nlinarith [neg_one_le_cos (2 * π * (t * z + u))]
  have s₀ := summable_rho' s0 0
  have s₁ := summable_wave s0 fun z => 2 * π * (t * z + u)
  have e (z : ℤ) : gauss s 0 z * .ofReal (1 + A * cos (2 * π * (t * z + u))) =
      .ofReal ((theta s 0)⁻¹ * (rho s (z - 0) + A * (rho s (z - 0) * cos (2 * π * (t * z + u))))) := by
    rw [gauss_apply s0, ← ENNReal.ofReal_mul (div_pos (rho_pos ..) θ).le]; congr 1; ring
  have w := wave hs h t u
  have w₀ := wave hs h 0 0
  simp only [mul_zero, zero_mul, add_zero, cos_zero, mul_one] at w₀
  simp only [mean, e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (inv_pos.2 θ).le (by nlinarith [mul_nonneg (rho_pos s (z - 0)).le (pos z)]))
    ((s₀.add (s₁.mul_left A)).mul_left _), tsum_mul_left, s₀.tsum_add (s₁.mul_left A), tsum_mul_left, chi, mul_assoc A, div_mul_eq_mul_div, ← w, ← w₀]
  rw [theta] at θ ⊢
  generalize (∑' n : ℤ, rho s (n - 0) * cos (2 * π * (t * n + u))) = X
  congr 1; field_simp
theorem mean_waves (hs : 0 < s') (h : 2 * π * s * s' = 1) : ∀ (m : ℕ) (t : Fin m → ℝ) (u : ℝ),
    mean (each m fun _ => gauss s) (fun g => .ofReal (1 + cos (2 * π * (∑ i, t i * g i + u)))) = .ofReal (1 + (∏ i, chi s' (t i)) * cos (2 * π * u))
  | 0, t, u => by simp [each]
  | m + 1, t, u => by
    have := mean_wave hs h (prod_nonneg fun i _ => chi_nonneg hs (t (Fin.succ i)))
      (prod_le_one₀ (s := univ) (fun i _ => chi_nonneg hs _) fun i _ => chi_le_one hs _) (t 0) u
    simp only [each_cons, mean_bind, mean_map, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, add_right_comm (t 0 * _),
      add_comm (t 0 * _ + u), mean_waves hs h m, this, mul_comm (chi s' (t 0))]

/-- The mean of a periodic Gaussian over a row is at most the sum of its damped coefficients. -/
theorem mean_theta_le (hs : 0 < s') (h : 2 * π * s * s' = 1) {w g : ℝ} (hw : 0 < w) (hg : 2 * π * g * w = 1) {m : ℕ} (t : Fin m → ℝ) (u : ℝ) :
    mean (each m fun _ => gauss s) (fun v => .ofReal (theta w (∑ i, t i * v i + u))) ≤
      .ofReal (w * √(2 * π)) * ∑' k : ℤ, .ofReal (rho g (k - 0)) * .ofReal (∏ i, chi s' (k * t i)) := by
  have g0 : g ≠ 0 := fun e => by simp [e] at hg
  have c0 : 0 ≤ w * √(2 * π) := by positivity
  have S := summable_rho' g0 0
  have T : ∑' k : ℤ, ENNReal.ofReal (rho g (k - 0)) = .ofReal (theta g 0) := tsum_weights g0 0
  have e (z : ℝ) : ENNReal.ofReal (theta w z) + .ofReal (w * √(2 * π)) * .ofReal (theta g 0) =
      .ofReal (w * √(2 * π)) * ∑' k : ℤ, .ofReal (rho g (k - 0)) * .ofReal (1 + cos (2 * π * (z * k + 0))) := by
    have k := wave hw hg z 0
    have S' := summable_wave g0 fun k => 2 * π * (z * k + 0)
    rw [mul_zero, cos_zero, mul_one] at k
    simp only [← ENNReal.ofReal_mul (rho_pos ..).le, mul_add (rho g _), mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by nlinarith [neg_one_le_cos (2 * π * (z * k + 0)), rho_pos g (k - 0)]) (S.add S'), S.tsum_add S',
      ← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_add (theta_pos hw z).le (mul_nonneg c0 (theta_pos' g0 0).le), mul_add, k, add_comm]
    rfl
  refine (ENNReal.add_le_add_iff_right (a := .ofReal (w * √(2 * π)) * .ofReal (theta g 0)) (by finiteness)).1 ?_
  rw [← mean_add_const]
  simp only [e]
  rw [mean_mul, ← mul_add, ← T, ← ENNReal.tsum_add]
  refine mul_le_mul_right ?_ _
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun k => ?_
  have a (v : Fin m → ℤ) : (∑ i, t i * v i + u) * k + 0 = ∑ i, k * t i * v i + k * u := by
    rw [add_zero, mul_comm, mul_add, mul_sum]; simp only [mul_assoc]
  have p := prod_nonneg (s := univ) fun i _ => chi_nonneg hs (k * t i)
  have := mean_waves hs h m (fun i => k * t i) (k * u)
  simp only [a, mul_left_comm _ (ENNReal.ofReal (rho g _)), ENNReal.tsum_mul_left]
  rw [mean] at this
  rw [this, ← mul_add_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add p zero_le_one]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by nlinarith [cos_le_one (2 * π * (k * u))])) _

/-- Near zero the characteristic function is a Gaussian weight, up to a small term. -/
theorem chi_le (hs : 0 < s) {t : ℝ} (ht : |t| ≤ 1 / 2) : chi s t ≤ rho s t + rho (2 * s) (1 / 2) * (1 + 2 * s * √(2 * π)) := by
  have one : 1 ≤ theta s 0 := (show rho s 0 = 1 by simp [rho]) ▸ rho_le_theta hs 0
  have s2 : 0 < 2 * s := by positivity
  refine (div_le_self (theta_pos hs t).le one).trans ?_
  rw [theta, (summable_rho hs t).tsum_eq_add_tsum_ite 0, Int.cast_zero, zero_sub, rho_neg]
  refine add_le_add_right (le_trans ?_ (mul_le_mul_of_nonneg_left (theta_le_add s2 t) (rho_pos ..).le)) _
  rw [theta, ← tsum_mul_left]
  have k (j : ℤ) : (if j = 0 then 0 else rho s (j - t)) ≤ rho (2 * s) (1 / 2) * rho (2 * s) (j - t) := by
    split_ifs with hj
    · exact (mul_pos (rho_pos ..) (rho_pos ..)).le
    have a : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have b : (1 / 2 : ℝ) ^ 2 ≤ (j - t) ^ 2 := sq_le_sq.2 (by rw [abs_of_pos (by norm_num)]; linarith [abs_sub_abs_le_abs_sub (j : ℝ) t])
    rw [rho, rho, rho, ← exp_add, exp_le_exp, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left b (sq_nonneg s), sq_nonneg s]
  exact Summable.tsum_le_tsum k (.of_nonneg_of_le (fun j => by split_ifs; exacts [le_rfl, (rho_pos ..).le]) k ((summable_rho s2 t).mul_left _))
    ((summable_rho s2 t).mul_left _)
theorem prod_le_add {ι : Type} (S : Finset ι) {x a : ι → ℝ} {δ : ℝ} (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i ≤ 1)
    (hδ : 0 ≤ δ) (h : ∀ i, x i ≤ a i + δ) : ∏ i ∈ S, x i ≤ ∏ i ∈ S, a i + #S * δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    have p := prod_le_one₀ (s := S) (fun i _ => h0 i) fun i _ => h1 i
    have p0 := prod_nonneg (s := S) fun i _ => h0 i
    have n : 0 ≤ #S * δ := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (h i) p0, mul_le_mul_of_nonneg_left ih (a0 i), mul_le_of_le_one_left n (a1 i), mul_le_of_le_one_right hδ p]

end Glaze.Game.Joined.Trials
