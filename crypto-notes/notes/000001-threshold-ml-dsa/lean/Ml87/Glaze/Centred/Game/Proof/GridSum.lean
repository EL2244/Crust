import Ml87.Glaze.Centred.Game.Proof.Keys
import Ml87.Glaze.Rime.Estimates.Proof.GaussJoin
import Ml87.Glaze.Common.Tools.GaussMass
-- A copy of `Glaze.Centred.Game.Proof.GridSum` at the constants of ML-DSA-87.
/-! # Waves under discrete Gaussians, by Poisson summation -/
noncomputable section
namespace Glaze.Game.Grid
open Common hiding Vec
open Common.Gauss Classical Real Function
open Finset (univ range)
open scoped ENNReal
variable {V : ℝ}

/-- The Fourier transform of the normal density of variance `V`. -/
def fall (V t : ℝ) : ℝ := exp (-(2 * π ^ 2 * V * t ^ 2))
theorem fall_pos (V t : ℝ) : 0 < fall V t := exp_pos _
theorem fall_eq (hV : 0 < V) (t : ℝ) : fall V t = rho (2 * π * √V)⁻¹ t := by
  have := pi_pos
  rw [fall, rho, inv_pow, mul_pow, sq_sqrt hV.le]; congr 1; field_simp
theorem fall_le (hV : 0 < V) {s t : ℝ} (h : s ^ 2 ≤ t ^ 2) : fall V t ≤ fall V s :=
  exp_le_exp.2 (neg_le_neg (by gcongr))
theorem summable_fall (hV : 0 < V) (t : ℝ) : Summable fun j : ℤ => fall V (j - t) := by
  simpa only [fall_eq hV] using summable_rho (s := (2 * π * √V)⁻¹) (by positivity) t
theorem sum_fall (hV : 0 < V) (t : ℝ) : ∑' j : ℤ, fall V (j - t) = theta (2 * π * √V)⁻¹ t := by simp only [fall_eq hV, theta]
theorem re_sum {w : ℤ → ℝ} (hw : Summable w) (φ : ℤ → ℝ) :
    ∑' n, w n * cos (φ n) = (∑' n, (w n : ℂ) * Complex.exp (φ n * Complex.I)).re := by
  rw [Complex.re_tsum (.of_norm (by simpa [Complex.norm_exp_ofReal_mul_I] using hw.abs))]
  simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
theorem wave (hV : 0 < V) (μ t u : ℝ) : ∑' e : ℤ, rho √V (e - μ) * cos (2 * π * (t * e + u)) =
    √V * √(2 * π) * ∑' j : ℤ, fall V (j - t) * cos (2 * π * ((t - j) * μ + u)) := by
  have ha : 0 < 1 / (2 * π * V) := by positivity
  have h := Complex.tsum_exp_neg_quadratic (a := ((1 / (2 * π * V) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; exact ha)
    (((μ / (2 * π * V) : ℝ) : ℂ) + Complex.I * t)
  have root : 1 / ((1 / (2 * π * V) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√V * √(2 * π) : ℝ) : ℂ) := by
    have : (1 / (2 * π * V)) ^ (1 / 2 : ℝ) = 1 / (√V * √(2 * π)) := by
      rw [← sqrt_eq_rpow, sqrt_div zero_le_one, sqrt_one, sqrt_mul (by positivity), mul_comm]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow ha.le, this, Complex.ofReal_div, Complex.ofReal_one,
      one_div_one_div]
  have hv : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have k := congrArg (Complex.exp (-μ ^ 2 / (2 * V) + 2 * π * u * Complex.I) * ·) h
  simp only [root] at k
  rw [mul_left_comm, ← tsum_mul_left, ← tsum_mul_left (a := Complex.exp _)] at k
  rw [re_sum (summable_rho (sqrt_pos.2 hV) μ), re_sum (summable_fall hV t), ← Complex.re_ofReal_mul]
  refine congrArg _ (.trans (tsum_congr fun n => ?_) (k.trans (congrArg _ (tsum_congr fun n => ?_))))
  · rw [rho, sq_sqrt hV.le, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  · rw [fall, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]; ring
theorem tail (hV : 0 < V) {a : ℝ} (h : 1.2 ≤ 4 * π ^ 2 * V * a) :
    (Summable fun i : ℕ => fall V (i + a)) ∧ ∑' i : ℕ, fall V (i + a) ≤ 1.5 * fall V a := by
  have third : exp (-1.2) ≤ 1 / 3 := by
    have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.2 by norm_num) 4
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) this)
  have term (i : ℕ) : fall V (i + a) ≤ fall V a * (1 / 3) ^ i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le third i) (fall_pos V a).le)
    rw [fall, fall, ← exp_nat_mul, ← exp_add]
    have : 0 ≤ π ^ 2 * V * (i : ℝ) ^ 2 := by positivity
    exact exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h i.cast_nonneg])
  have geo := (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)).mul_left (fall V a)
  have s := geo.summable.of_nonneg_of_le (fun i => (fall_pos V _).le) term
  exact ⟨s, (s.tsum_le_tsum term geo.summable).trans_eq (by rw [geo.tsum_eq]; norm_num [mul_comm])⟩
theorem bounded (hV : 0 < V) {a : ℝ} (h : 1.2 ≤ 4 * π ^ 2 * V * a) {f : ℕ → ℝ} (hf : ∀ i : ℕ, |f i| ≤ fall V (i + a)) :
    Summable f ∧ |∑' i, f i| ≤ 1.5 * fall V a :=
  ⟨(tail hV h).1.of_norm_bounded hf, (tsum_of_norm_bounded (f := f) (tail hV h).1.hasSum hf).trans (tail hV h).2⟩
theorem split (hV : 1 / 16 ≤ V) {t : ℝ} (ht : |t| ≤ 1 / 2) {c : ℤ → ℝ} (hc : ∀ j, |c j| ≤ 1) :
    |∑' j : ℤ, fall V (j - t) * c j - fall V t * c 0| ≤ 3 * fall V (1 - |t|) := by
  have h0 : 0 < V := by linarith
  have h : 1.2 ≤ 4 * π ^ 2 * V * (1 - |t|) := by
    nlinarith [mul_le_mul hV (show 1 / 2 ≤ 1 - |t| by linarith) (by norm_num) h0.le, pi_sq_gt]
  have term (i : ℕ) {j : ℤ} (e : |(j : ℝ)| = i + 1) : |fall V (j - t) * c j| ≤ fall V (i + (1 - |t|)) := by
    rw [abs_mul, abs_of_pos (fall_pos ..)]
    refine (mul_le_of_le_one_right (fall_pos ..).le (hc j)).trans (fall_le h0 (sq_le_sq.2 ?_))
    have := abs_sub_abs_le_abs_sub (j : ℝ) t
    rw [abs_of_nonneg (by linarith [i.cast_nonneg (α := ℝ)])]; linarith
  have a := bounded h0 h fun i => term i (j := i + 1) (by push_cast; exact abs_of_pos (by positivity))
  have b := bounded h0 h fun i => term i (j := -(i + 1)) (by push_cast; rw [abs_neg]; exact abs_of_pos (by positivity))
  rw [tsum_of_add_one_of_neg_add_one (f := fun j : ℤ => fall V (j - t) * c j) a.1 b.1,
    show fall V ((0 : ℤ) - t) = fall V t by simp [fall], add_right_comm, add_sub_cancel_right]
  exact (abs_add_le ..).trans (by linarith [a.2, b.2])
/-- A slow wave keeps its phase and loses the factor `fall V t`. -/
theorem wave_near (hV : 1 / 16 ≤ V) {t : ℝ} (ht : |t| ≤ 1 / 2) (μ u : ℝ) :
    |(∑' e : ℤ, rho √V (e - μ) * cos (2 * π * (t * e + u))) / (√V * √(2 * π)) - fall V t * cos (2 * π * (t * μ + u))| ≤
      3 * fall V (1 - |t|) := by
  have h0 : 0 < V := by linarith
  rw [wave h0, mul_div_cancel_left₀ _ (by positivity)]
  simpa using split hV ht fun j => abs_cos_le_one (2 * π * ((t - j) * μ + u))
/-- The first `K` waves of the sum of the weights. -/
theorem theta_near (hV : 0 < V) (K : ℕ) (h : 1.2 ≤ 4 * π ^ 2 * V * (K + 1)) (u : ℝ) :
    |theta √V u / (√V * √(2 * π)) - (1 + ∑ k ∈ range K, 2 * fall V (k + 1) * cos (2 * π * ((k + 1) * u)))| ≤ 3 * fall V (K + 1) := by
  have w := wave hV u 0 0
  simp only [zero_mul, add_zero, mul_zero, cos_zero, mul_one, sub_zero, zero_sub] at w
  let f (i : ℕ) : ℝ := fall V (i + 1) * cos (2 * π * ((i + 1) * u))
  have term (i : ℕ) : |f i| ≤ fall V (i + 1) := by
    rw [abs_mul, abs_of_pos (fall_pos ..)]; exact mul_le_of_le_one_right (fall_pos ..).le (abs_cos_le_one _)
  have far := bounded hV h (f := fun i => f (i + K)) fun i => (term _).trans_eq (by push_cast; rw [add_assoc])
  have s := (summable_nat_add_iff K).1 far.1
  have a (i : ℕ) : fall V ((i + 1 : ℤ) : ℝ) * cos (2 * π * (-((i + 1 : ℤ) : ℝ) * u)) = f i := by
    push_cast; rw [neg_mul, mul_neg, cos_neg]
  have b (i : ℕ) : fall V ((-(i + 1) : ℤ) : ℝ) * cos (2 * π * (-((-(i + 1) : ℤ) : ℝ) * u)) = f i := by
    push_cast; rw [neg_neg, fall, neg_sq]; rfl
  rw [theta, w, mul_div_cancel_left₀ _ (by positivity), tsum_of_add_one_of_neg_add_one
    (f := fun j : ℤ => fall V j * cos (2 * π * (-j * u))) (by simpa only [a] using s) (by simpa only [b] using s)]
  have sum : ∑ k ∈ range K, 2 * fall V (k + 1) * cos (2 * π * ((k + 1) * u)) = 2 * ∑ k ∈ range K, f k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => mul_assoc ..
  have := abs_le.1 far.2
  simp only [a, b, ← s.sum_add_tsum_nat_add K]
  rw [sum, show fall V ((0 : ℤ) : ℝ) * cos (2 * π * (-((0 : ℤ) : ℝ) * u)) = 1 by simp [fall]]
  exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The characteristic function of the discrete Gaussian of variance `V` at `2 π t`. -/
def chi (V t : ℝ) : ℝ := (∑' j : ℤ, fall V (j - t)) / ∑' j : ℤ, fall V j
theorem chi_eq (hV : 0 < V) (t : ℝ) : chi V t = theta (2 * π * √V)⁻¹ t / theta (2 * π * √V)⁻¹ 0 := by
  simp only [chi, ← sum_fall hV, sub_zero]
theorem fall_le_theta (hV : 0 < V) (t : ℝ) (n : ℤ) : fall V (t - n) ≤ theta (2 * π * √V)⁻¹ t := by
  rw [← sum_fall hV]
  exact le_trans (fall_le hV (by ring_nf; rfl)) ((summable_fall hV t).le_tsum n fun _ _ => (fall_pos ..).le)
theorem theta_le_fall (hV : 1 / 16 ≤ V) {t : ℝ} (n : ℤ) (h : |t - n| ≤ 1 / 2) :
    theta (2 * π * √V)⁻¹ t ≤ fall V (t - n) + 3 * fall V (1 - |t - n|) := by
  have := (abs_le.1 (split hV h (c := fun _ => 1) fun _ => abs_one.le)).2
  simp only [mul_one, sum_fall (show 0 < V by linarith)] at this
  rw [← theta_add_int _ _ n, sub_add_cancel] at this
  linarith
theorem chi_nonneg (V t : ℝ) : 0 ≤ chi V t := div_nonneg (tsum_nonneg fun _ => (fall_pos ..).le) (tsum_nonneg fun _ => (fall_pos ..).le)
theorem chi_le_one (hV : 0 < V) (t : ℝ) : chi V t ≤ 1 := by
  have s : 0 < (2 * π * √V)⁻¹ := by positivity
  rw [chi_eq hV]; exact (div_le_one (theta_pos s 0)).2 (theta_le_zero s t)
theorem chi_le (hV : 1 / 16 ≤ V) {t : ℝ} (n : ℤ) (h : |t - n| ≤ 1 / 2) :
    chi V t ≤ exp (-(2 * π ^ 2 * V * (t - n) ^ 2) + 3 * exp (-(2 * π ^ 2 * V * (1 - 2 * |t - n|)))) := by
  have h0 : 0 < V := by linarith
  have one := fall_le_theta h0 0 0
  rw [Int.cast_zero, sub_zero, show fall V 0 = 1 by simp [fall]] at one
  rw [chi_eq h0, exp_add]
  refine (div_le_self (theta_pos (by positivity) t).le one).trans ((theta_le_fall hV n h).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
  rw [mul_add, mul_one, add_comm, mul_left_comm, ← exp_add, fall, fall, ← sq_abs (t - n)]
  congr 3; ring
theorem le_chi (hV : 1 / 16 ≤ V) (t : ℝ) (n : ℤ) : exp (-(2 * π ^ 2 * V * (t - n) ^ 2) - 3 * fall V 1) ≤ chi V t := by
  have h0 : 0 < V := by linarith
  have top := theta_le_fall hV (t := 0) 0 (by norm_num)
  rw [Int.cast_zero, sub_zero, abs_zero, sub_zero, show fall V 0 = 1 by simp [fall], add_comm] at top
  rw [chi_eq h0, exp_sub]
  exact div_le_div₀ (theta_pos (by positivity) t).le (fall_le_theta h0 t n) (theta_pos (by positivity) 0) (top.trans (add_one_le_exp _))
theorem mean_wave (hV : 0 < V) {A : ℝ} (hA : |A| ≤ 1) (t u : ℝ) :
    mean (gauss √V) (fun z => .ofReal (1 + A * cos (2 * π * (t * z + u)))) = .ofReal (1 + A * chi V t * cos (2 * π * u)) := by
  have s := sqrt_pos.2 hV
  have θ := theta_pos s 0
  have pos (z : ℤ) : 0 ≤ 1 + A * cos (2 * π * (t * z + u)) := by
    have := abs_le.1 ((abs_mul A (cos (2 * π * (t * z + u)))).trans_le (mul_le_one₀ hA (abs_nonneg _) (abs_cos_le_one _)))
    linarith [this.1]
  have s₀ := summable_rho s 0
  have s₁ : Summable fun z : ℤ => rho √V (z - 0) * cos (2 * π * (t * z + u)) := s₀.of_norm_bounded fun z => by
    rw [norm_mul, norm_of_nonneg (rho_pos ..).le]; exact mul_le_of_le_one_right (rho_pos ..).le (abs_cos_le_one _)
  have e (z : ℤ) : gauss √V 0 z * .ofReal (1 + A * cos (2 * π * (t * z + u))) =
      .ofReal ((theta √V 0)⁻¹ * (rho √V (z - 0) + A * (rho √V (z - 0) * cos (2 * π * (t * z + u))))) := by
    rw [gauss_apply s.ne', ← ENNReal.ofReal_mul (div_pos (rho_pos ..) θ).le]; congr 1; ring
  have w := wave hV 0 t u
  have w₀ := wave hV 0 0 0
  simp only [mul_zero, zero_mul, zero_add, add_zero, cos_zero, mul_one, tsum_mul_right] at w w₀
  simp only [mean, e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (inv_pos.2 θ).le (by nlinarith [mul_nonneg (rho_pos √V (z - 0)).le (pos z)]))
    ((s₀.add (s₁.mul_left A)).mul_left _), tsum_mul_left, s₀.tsum_add (s₁.mul_left A), tsum_mul_left, w]
  rw [theta, w₀] at θ
  rw [theta, w₀, chi]
  simp only [sub_zero] at θ ⊢
  have := right_ne_zero_of_mul θ.ne'
  congr 1; field_simp

end Glaze.Game.Grid
