import Rime.Proof.Figures.NormalGrid
import Rime.Proof.Figures.Plan
open Common
noncomputable section
namespace Rime.Constants
open Classical Shared.Games Real MeasureTheory ProbabilityTheory
open Common.Gauss (rho theta)
open scoped ENNReal NNReal

theorem avg_le {α : Type} (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : avg p f ≤ avg p g :=
  ENNReal.tsum_le_tsum fun x => mul_le_mul_right (h x) _
theorem avg_const_mul {α : Type} (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) : avg p (fun x => c * f x) = c * avg p f := by
  simp only [avg, ← ENNReal.tsum_mul_left, mul_left_comm]
theorem avg_of_const {α : Type} (p : PMF α) (c : ℝ≥0∞) : avg p (fun _ => c) = c := by
  simp [avg, ENNReal.tsum_mul_right]
theorem avg_plus {α : Type} (p : PMF α) (f g : α → ℝ≥0∞) : avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp only [avg, mul_add, ENNReal.tsum_add]
theorem avg_of_bind {α β : Type} (p : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    avg (p.bind k) f = avg p fun a => avg (k a) f := by
  simp only [avg, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem avg_of_pure {α : Type} (a : α) (f : α → ℝ≥0∞) : avg (PMF.pure a) f = f a := by
  rw [avg, tsum_eq_single a fun b hb => by simp [hb]]; simp
theorem avg_xi (f : ℝ → ℝ≥0∞) : avg xiLaw (fun x => f x) =
    avg (gauss √(2 ^ 32 - 16) 0) fun a => avg (gauss √(2 ^ 28) 0) fun b => f (2 ^ 12 * a + 1 * b) := by
  change avg (PMF.bind _ fun a => PMF.bind _ fun b => PMF.pure _) _ = _
  simp only [avg_of_bind, avg_of_pure]; push_cast; norm_num
theorem nv_scale (s B : ℝ) (f : ℝ → ℝ≥0∞) : nv B (fun y => f (s * y)) = nv (s * B) f := by simp only [nv, mul_assoc]

theorem wide_a : (65535 : ℝ) ≤ √(2 ^ 32 - 16) := Real.le_sqrt_of_sq_le (by norm_num)
theorem wide_b : √(2 ^ 28 : ℝ) = 16384 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
theorem outer {T B : ℝ} (hT : 16383 ≤ T) (hB : 0 < B) (hB' : B ≤ 2 ^ 28 + 1) (e : B ^ 2 = 2 ^ 56 - 2 ^ 28 + T ^ 2)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    avg (gauss √(2 ^ 32 - 16) 0) (fun a => nv T fun u => f (2 ^ 12 * a + u)) ≤ .ofReal (1 + 1 / 2 ^ 109) * nv B f ∧
    .ofReal (1 - 1 / 2 ^ 109) * nv B f ≤ avg (gauss √(2 ^ 32 - 16) 0) (fun a => nv T fun u => f (2 ^ 12 * a + u)) := by
  have k : ∀ x : ℝ, 65535 ≤ x → 1.99 * B ≤ x * T := fun x hx => by nlinarith
  refine grid_mean (le_trans (by norm_num) wide_a) (by linarith) hB ?_ ((le_div_iff₀ hB).2 (k _ wide_a)) hf
  rw [e, Real.sq_sqrt (by norm_num)]; norm_num
theorem xi_upper {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    avg xiLaw (fun x => nv 2 fun u => f (x + u)) ≤ .ofReal (1 + 2 ^ (-100 : ℤ)) * nv √(2 ^ 56 + 4) f := by
  have t1 : (16384 : ℝ) ≤ √(2 ^ 28 + 4) := Real.le_sqrt_of_sq_le (by norm_num)
  have t2 : √(2 ^ 28 + 4 : ℝ) ≤ 16385 := Real.sqrt_le_iff.2 (by norm_num)
  rw [avg_xi fun x => nv 2 fun u => f (x + u), wide_b]
  have inner : ∀ a : ℤ, avg (gauss 16384 0) (fun b => nv 2 fun u => f (2 ^ 12 * a + 1 * b + u)) ≤
      .ofReal (1 + 1 / 2 ^ 109) * nv √(2 ^ 28 + 4) fun u => f (2 ^ 12 * a + u) := fun a => by
    simp only [add_assoc]
    exact (grid_mean (h := 1) (by norm_num) two_pos (by linarith) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
      ((le_div_iff₀ (by positivity)).2 (le_trans (mul_le_mul_of_nonneg_left t2 (by norm_num)) (by norm_num))) (f := fun u => f (2 ^ 12 * a + u)) (hf.comp (by fun_prop))).1
  refine (avg_le _ inner).trans ?_
  rw [avg_const_mul]
  refine (mul_le_mul_right (outer (B := √(2 ^ 56 + 4)) (by linarith) (by positivity) (Real.sqrt_le_iff.2 (by norm_num))
    (by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num) hf).1 _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  gcongr; norm_num
theorem xi_lower {f g : ℝ → ℝ≥0∞} (hg : Measurable g) (h : ∀ c x : ℝ, g (c + x) ≤ avg (gauss 2 x) fun k => f (c + 1 * k)) :
    .ofReal (1 - 2 ^ (-100 : ℤ)) * nv √(2 ^ 56 - 4) g ≤ avg xiLaw fun x => f x := by
  have t1 : (16383 : ℝ) ≤ √(2 ^ 28 - 4) := Real.le_sqrt_of_sq_le (by norm_num)
  rw [avg_xi f, wide_b]
  have inner : ∀ a : ℤ, .ofReal (1 - 1 / 2 ^ 109) * nv √(2 ^ 28 - 4) (fun u => g (2 ^ 12 * a + u)) ≤
      avg (gauss 16384 0) (fun b => f (2 ^ 12 * a + 1 * b)) := fun a =>
    le_trans (mul_le_mul_right (nv_mono _ fun u => h _ u) _) (round_le (by linarith) (by norm_num)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num) _)
  refine le_trans ?_ (avg_le _ inner)
  rw [avg_const_mul]
  refine le_trans ?_ (mul_le_mul_right (outer (B := √(2 ^ 56 - 4)) t1 (by positivity) (Real.sqrt_le_iff.2 (by norm_num))
    (by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num) hg).2 _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  gcongr; norm_num
theorem xi_exp (s : ℝ) : ∃ r r' : ℝ, 1 - 1 / 2 ^ 109 ≤ r ∧ r ≤ 1 ∧ 1 - 1 / 2 ^ 109 ≤ r' ∧ r' ≤ 1 ∧
    avg xiLaw (fun x => .ofReal (exp (-s * x))) = .ofReal (r * r' * exp (2 ^ 55 * s ^ 2)) := by
  have a := wide_a
  have one : ∀ σ u : ℝ, 0 < σ → theta σ u / theta σ 0 ≤ 1 := fun σ u p =>
    (div_le_one (Gauss.theta_pos p 0)).2 (theta_le_zero p u)
  have b := (theta_ratio (σ := 16384) (by norm_num) (0 - s * 16384 ^ 2) 0).1
  refine ⟨_, _, (theta_ratio (σ := √(2 ^ 32 - 16)) (le_trans (by norm_num) a) (0 - s * 2 ^ 12 * √(2 ^ 32 - 16) ^ 2) 0).1,
    one _ _ (by linarith), b, one _ _ (by norm_num), ?_⟩
  rw [avg_xi fun x => .ofReal (exp (-s * x)), wide_b]
  set r' := theta 16384 (0 - s * 16384 ^ 2) / theta 16384 0
  have inner : ∀ k : ℤ, avg (gauss 16384 0) (fun b => .ofReal (exp (-s * (2 ^ 12 * k + 1 * b)))) =
      .ofReal r' * .ofReal (exp (s ^ 2 * 16384 ^ 2 / 2 - s * 2 ^ 12 * k)) := fun k => by
    have := gauss_exp (σ := 16384) (by norm_num) 0 (-(s * 2 ^ 12 * k)) s
    rw [← ENNReal.ofReal_mul (by linarith), mul_comm r']
    convert this using 4 with b
    · ring
    · ring
  simp only [inner]
  rw [avg_const_mul, gauss_exp (by linarith), ← ENNReal.ofReal_mul (by linarith), Real.sq_sqrt (by norm_num)]
  rw [show s ^ 2 * 16384 ^ 2 / 2 - s * 2 ^ 12 * 0 + (s * 2 ^ 12) ^ 2 * (2 ^ 32 - 16) / 2 = 2 ^ 55 * s ^ 2 by ring]
  congr 1; ring

theorem between : Between := fun s φ μ _ _ hφ => by
  intro δ
  have d0 : 0 ≤ 1 + δ := by norm_num [δ]
  have d1 : 0 ≤ 1 - δ := by norm_num [δ]
  have up : ∀ F : ℝ → ℝ≥0∞, Measurable F → (∀ a T, F a ≤ nv T fun u => F (a - T ^ 2 / 2 - u)) →
      avg xiLaw (fun x => F (μ - s * x)) ≤ .ofReal (1 + δ) * nv (s * √(2 ^ 56 + 4)) fun y => F (μ - 2 * s ^ 2 - y) := by
    intro F hF noise
    rw [← nv_scale s _ fun y => F (μ - 2 * s ^ 2 - y)]
    refine le_trans (avg_le _ fun x => (noise _ (s * 2)).trans (le_of_eq ?_))
      (xi_upper (f := fun y => F (μ - 2 * s ^ 2 - s * y)) (hF.comp (by fun_prop)))
    rw [← nv_scale]; congr 1; funext u; congr 1; ring
  obtain ⟨r, r', h1, h2, h3, h4, e⟩ := xi_exp s
  have p := exp_pos (2 ^ 55 * s ^ 2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ENNReal.ofReal_mul d0, ofReal_put hφ]
    exact up (fun a => .ofReal (φ - exp a)) (by fun_prop) (put_noise φ)
  · rw [ENNReal.ofReal_mul d0, ofReal_call]
    exact up (fun a => .ofReal (φ * exp a - 1)) (by fun_prop) (call_noise hφ)
  · rw [ENNReal.ofReal_mul d1, ofReal_put hφ, ← nv_scale s _ fun y => .ofReal (φ - exp (μ + 2 * s ^ 2 + δ - y))]
    refine xi_lower (f := fun x => .ofReal (φ - exp (μ - s * x))) (by fun_prop) fun c x => ?_
    refine sub_le_of (exp_pos _).le (m := avg (gauss 2 x) fun k => .ofReal (exp (μ - s * c - s * k))) ?_ ?_
    · rw [← avg_plus, ← avg_of_const (gauss 2 x) (.ofReal φ)]
      refine avg_le _ fun k => ?_
      rw [show μ - s * (c + 1 * k) = μ - s * c - s * k by ring]; exact split_le φ (exp_pos _).le
    · rw [gauss_exp two_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      have t := (theta_ratio (σ := 2) (by norm_num) (x - s * 2 ^ 2) x).2
      have q : 1 + 1 / 2 ^ 109 ≤ exp δ := le_trans (by norm_num [δ]) (add_one_le_exp δ)
      rw [show μ + 2 * s ^ 2 + δ - s * (c + x) = (μ - s * c - s * x + s ^ 2 * 2 ^ 2 / 2) + δ by ring, exp_add _ δ]
      gcongr; exact t.trans q
  · rw [e]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ p.le)
    exact le_trans (by norm_num [δ]) (mul_le_mul h1 h3 (by norm_num) (by linarith))
  · rw [e]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left p.le (mul_le_one₀ h2 (by linarith) h4))
end Rime.Constants
