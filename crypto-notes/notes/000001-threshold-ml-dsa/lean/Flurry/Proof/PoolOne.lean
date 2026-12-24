import Flurry.Proof.Tool
import Flurry.Proof.Base.GaussD
import Common.Tools.GaussTheta
import Common.Tools.GaussBand
import Common.Tools.GaussMeasure
import Common.Dist
import Common.Tools.Mean
/-! # The pool: a nonce beside a sum of nonces, against the sum drawn first, on one coordinate -/
noncomputable section
open Common
namespace Flurry.Pool
open Classical Finset Function Gauss Real
open scoped ENNReal

theorem rho_split {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : c ^ 2 = a ^ 2 + b ^ 2) (y u : ℝ) :
    Gauss.rho a u * Gauss.rho b (y - u) = Gauss.rho c y * Gauss.rho (a * b / c) (u - a ^ 2 * y / c ^ 2) := by
  unfold Gauss.rho
  rw [← exp_add, ← exp_add, div_pow, mul_pow, h]
  congr 1
  field_simp
  ring
/-- The factor for rounding on one coordinate. -/
def ratio : ℝ := ((1 + Gauss.delta 2) / (1 - Gauss.delta 2)) ^ 3
theorem small : 0 < 1 - Gauss.delta 2 := Gauss.one_sub_delta_pos (by norm_num)
theorem ratio_pos : 0 < ratio := pow_pos (div_pos (Gauss.one_add_delta_pos 2) small) 3
theorem thetas {σ s1 s2 a b d : ℝ} (h1 : 2 ≤ σ) (h2 : 2 ≤ s1) (h3 : 2 ≤ s2) (h4 : 2 ≤ a) (h5 : 2 ≤ b) (h6 : 2 ≤ d)
    (e : σ * s1 * d = s2 * a * b) (μ ν : ℝ) :
    Gauss.theta s2 0 * Gauss.theta a 0 * Gauss.theta b μ ≤ ratio * (Gauss.theta σ 0 * Gauss.theta s1 0 * Gauss.theta d ν) := by
  have two : (0 : ℝ) < 2 := two_pos
  have k : 0 < √(2 * π) := by positivity
  have p := small
  have p' := Gauss.one_add_delta_pos 2
  calc Gauss.theta s2 0 * Gauss.theta a 0 * Gauss.theta b μ
      ≤ s2 * √(2 * π) * (1 + Gauss.delta 2) * (a * √(2 * π) * (1 + Gauss.delta 2)) * (b * √(2 * π) * (1 + Gauss.delta 2)) := by
        have := Gauss.theta_nonneg a 0; have := Gauss.theta_nonneg b μ
        gcongr
        exacts [(Gauss.theta_mem two h3 0).2, (Gauss.theta_mem two h4 0).2, (Gauss.theta_mem two h5 μ).2]
    _ = ratio * (σ * √(2 * π) * (1 - Gauss.delta 2) * (s1 * √(2 * π) * (1 - Gauss.delta 2)) * (d * √(2 * π) * (1 - Gauss.delta 2))) := by
        have : s2 * √(2 * π) * (1 + Gauss.delta 2) * (a * √(2 * π) * (1 + Gauss.delta 2)) * (b * √(2 * π) * (1 + Gauss.delta 2)) =
          σ * s1 * d * (√(2 * π) * (1 + Gauss.delta 2)) ^ 3 := by rw [e]; ring
        rw [this, ratio]; field_simp
    _ ≤ _ := by
        have := ratio_pos; have := Gauss.theta_nonneg σ 0; have := Gauss.theta_nonneg s1 0
        gcongr
        exacts [(Gauss.theta_mem two h1 0).1, (Gauss.theta_mem two h2 0).1, (Gauss.theta_mem two h6 ν).1]
/-- The masses on one coordinate, for widths with s2² = σ² + s1² and a² + b² = (σ s1/s2)². -/
theorem masses {σ s1 s2 a b : ℝ} (h1 : 2 ≤ σ) (h2 : 2 ≤ s1) (h3 : 2 ≤ s2) (h4 : 2 ≤ a) (h5 : 2 ≤ b)
    (h6 : 2 ≤ a * b / (σ * s1 / s2)) (e : s2 ^ 2 = σ ^ 2 + s1 ^ 2) (e' : (σ * s1 / s2) ^ 2 = a ^ 2 + b ^ 2) (x r : ℤ) :
    gauss σ 0 x * gauss s1 0 (r - x) ≤
      .ofReal ratio * (gauss s2 0 r * ∑' u, gauss a 0 u * gauss b (σ ^ 2 * r / s2 ^ 2) (x - u)) := by
  have p1 : 0 < σ := by linarith
  have p2 : 0 < s1 := by linarith
  have p3 : 0 < s2 := by linarith
  have p4 : 0 < a := by linarith
  have p5 : 0 < b := by linarith
  set c := σ * s1 / s2 with hc
  set μ := σ ^ 2 * r / s2 ^ 2 with hμ
  have p6 : 0 < a * b / c := by linarith
  have t1 := Gauss.theta_pos p1 0; have t2 := Gauss.theta_pos p2 0; have t3 := Gauss.theta_pos p3 0; have t4 := Gauss.theta_pos p4 0
  have t5 := Gauss.theta_pos p5 μ
  have t6 := Gauss.theta_pos p6 (a ^ 2 * (x - μ) / c ^ 2)
  have q1 := Gauss.rho_pos c (x - μ); have q2 := Gauss.rho_pos s2 r
  have each_u : ∀ u : ℤ, gauss a 0 u * gauss b μ (x - u) = .ofReal (Gauss.rho c (x - μ) / (Gauss.theta a 0 * Gauss.theta b μ)) *
      .ofReal (Gauss.rho (a * b / c) (u - a ^ 2 * (x - μ) / c ^ 2)) := fun u => by
    rw [Gauss.gauss_apply p4.ne', Gauss.gauss_apply p5.ne', ← ENNReal.ofReal_mul (div_pos (Gauss.rho_pos ..) t4).le,
      ← ENNReal.ofReal_mul (by positivity), div_mul_div_comm, sub_zero, div_mul_eq_mul_div, ← rho_split p4 p5 e']
    congr 4
    push_cast; ring
  have sum_u : ∑' u : ℤ, ENNReal.ofReal (Gauss.rho (a * b / c) (u - a ^ 2 * (x - μ) / c ^ 2)) =
      .ofReal (Gauss.theta (a * b / c) (a ^ 2 * (x - μ) / c ^ 2)) := Gauss.tsum_weights p6.ne' _
  simp only [each_u]
  rw [ENNReal.tsum_mul_left, sum_u, Gauss.gauss_apply p1.ne', Gauss.gauss_apply p2.ne', Gauss.gauss_apply p3.ne',
    ← ENNReal.ofReal_mul (div_pos (Gauss.rho_pos ..) t1).le, ← ENNReal.ofReal_mul (by positivity), sub_zero, sub_zero, sub_zero,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ratio_pos.le, div_mul_div_comm, Int.cast_sub,
    rho_split p1 p2 e, ← hc, ← hμ]
  refine ENNReal.ofReal_le_ofReal ?_
  have pc : 0 < c := by positivity
  have key := thetas h1 h2 h3 h4 h5 h6 (by rw [hc]; field_simp) μ (a ^ 2 * (x - μ) / c ^ 2)
  rw [show ratio * (Gauss.rho s2 r / Gauss.theta s2 0 * (Gauss.rho c (x - μ) / (Gauss.theta a 0 * Gauss.theta b μ) *
      Gauss.theta (a * b / c) (a ^ 2 * (x - μ) / c ^ 2))) = Gauss.rho s2 r * Gauss.rho c (x - μ) *
      (ratio * Gauss.theta (a * b / c) (a ^ 2 * (x - μ) / c ^ 2)) / (Gauss.theta s2 0 * Gauss.theta a 0 * Gauss.theta b μ) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity), mul_assoc _ (ratio * _)]
  exact mul_le_mul_of_nonneg_left (key.trans_eq (by ring)) (by positivity)
/-- A part of width a splits off a nonce of width σ, given any sum that holds it. -/
def Splits (a σ : ℝ) : Prop := 0 < σ ∧ 2 * a ^ 2 + 18 ≤ σ ^ 2
theorem Splits.of_half {a σ : ℝ} (ha : 3 ≤ a) (h : 2 * a ≤ σ) : Splits a σ := ⟨by linarith, by nlinarith⟩
/-- The same for means, at the widths of the pool. -/
theorem one {σ a : ℝ} (ha : 3 ≤ a) (hσ : Splits a σ) {g : ℕ} (hg : 1 ≤ g) (f : ℤ → ℤ → ℝ≥0∞) :
    mean (gauss (σ * √(1 : ℕ))) (fun x => mean (gauss (σ * √g)) fun p => f x (p + x)) ≤
      .ofReal ratio * mean (gauss (σ * √(g + 1 : ℕ))) fun r =>
        mean (gauss √(σ ^ 2 * g / (g + 1) - a ^ 2) (r / (g + 1))) fun v => mean (gauss a) fun u => f (u + v) r := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨p1, hσ⟩ := hσ
  have s2 : 2 ≤ σ := abs_le_of_sq_le_sq' (by nlinarith) p1.le |>.2
  have r1 : 1 ≤ √(g : ℝ) := by simpa using sqrt_le_sqrt hg'
  have r2 : 1 ≤ √((g + 1 : ℕ) : ℝ) := by
    simp
  have e1 : (σ * √g) ^ 2 = σ ^ 2 * g := by rw [mul_pow, sq_sqrt (by positivity)]
  have e2 : (σ * √(g + 1 : ℕ)) ^ 2 = σ ^ 2 * (g + 1) := by rw [mul_pow, sq_sqrt (by positivity)]; push_cast; ring
  have half : a ^ 2 + 9 ≤ σ ^ 2 * g / (g + 1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg a, mul_le_mul_of_nonneg_right hσ (by linarith : (0 : ℝ) ≤ g)]
  have e3 : √(σ ^ 2 * g / (g + 1) - a ^ 2) ^ 2 = σ ^ 2 * g / (g + 1) - a ^ 2 := sq_sqrt (by nlinarith [sq_nonneg a])
  have e4 : (σ * (σ * √g) / (σ * √(g + 1 : ℕ))) ^ 2 = σ ^ 2 * g / (g + 1) := by
    rw [div_pow, mul_pow σ, e1, e2]; field_simp
  have b3 : 3 ≤ √(σ ^ 2 * g / (g + 1) - a ^ 2) := le_sqrt_of_sq_le (by linarith)
  generalize √(σ ^ 2 * g / (g + 1) - a ^ 2) = b at *
  have m := masses (σ := σ) (s1 := σ * √g) (s2 := σ * √(g + 1 : ℕ)) (a := a) (b := b) (by linarith) (by nlinarith)
    (by nlinarith) (by linarith) (by linarith) (by
      have pc : 0 < σ * (σ * √g) / (σ * √(g + 1 : ℕ)) := by positivity
      generalize σ * (σ * √g) / (σ * √(g + 1 : ℕ)) = c at *
      rw [le_div_iff₀ pc]
      refine abs_le_of_sq_le_sq' ?_ (by nlinarith) |>.2
      have ha2 : 9 ≤ a ^ 2 := by nlinarith
      have hb2 : 9 ≤ b ^ 2 := by nlinarith
      nlinarith [mul_le_mul ha2 hb2 (by norm_num) (by positivity), mul_le_mul_of_nonneg_left hb2 (sq_nonneg a),
        mul_le_mul_of_nonneg_left ha2 (sq_nonneg b)]) (by rw [e1, e2]; ring) (by rw [e4, e3]; ring)
  have c1 : ∀ r : ℤ, σ ^ 2 * r / (σ * √(g + 1 : ℕ)) ^ 2 = r / (g + 1) := fun r => by rw [e2]; field_simp
  simp only [c1] at m
  have l : ∀ x : ℤ, mean (gauss (σ * √g)) (fun p => f x (p + x)) = ∑' r, gauss (σ * √g) 0 (r - x) * f x r := fun x => by
    rw [← (Equiv.addRight x).tsum_eq]; simp [mean]
  have s : ∀ (r : ℤ) (u : ℤ), mean (gauss b (r / (g + 1))) (fun v => f (u + v) r) =
      ∑' x, gauss b (r / (g + 1)) (x - u) * f x r := fun r u => by
    rw [← (Equiv.addLeft u).tsum_eq]; simp [mean]
  simp only [mean_comm (gauss b _) (gauss a), l, s, Nat.cast_one, sqrt_one, mul_one]
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← mul_assoc]
  refine (mul_le_mul_left (m x r) _).trans_eq ?_
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, mul_assoc]
end Flurry.Pool
