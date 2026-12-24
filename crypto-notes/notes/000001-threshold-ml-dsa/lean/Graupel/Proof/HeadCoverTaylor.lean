import Graupel.Proof.HeadCoverUnit
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Cov
open Finset Real

theorem re_sum (y : ℝ) (n : ℕ) : (∑ m ∈ range (2 * n), (y * Complex.I) ^ m / m.factorial).re =
    ∑ k ∈ range n, (-1) ^ k * y ^ (2 * k) / (2 * k).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((y : ℂ) * Complex.I) ^ (2 * n) = ((-1) ^ n * y ^ (2 * n) : ℝ) := by
      rw [mul_pow, pow_mul Complex.I, Complex.I_sq]; push_cast; ring
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, Complex.add_re, Complex.add_re, ih, pow_succ, e,
      Complex.div_natCast_re, Complex.div_natCast_re, Complex.ofReal_re]
    generalize (-1) ^ n * y ^ (2 * n) = r
    simp
theorem cos_taylor (n : ℕ) (y : ℝ) (h : |y| ≤ n) :
    |cos y - ∑ k ∈ range n, (-1) ^ k * y ^ (2 * k) / (2 * k).factorial| ≤ y ^ (2 * n) / (2 * n).factorial * 2 := by
  have hn : ‖(y : ℂ) * Complex.I‖ = |y| := by simp
  have := Complex.exp_bound' (x := y * Complex.I) (n := 2 * n)
    (by rw [hn, div_le_iff₀ (by positivity)]; push_cast; linarith)
  rw [hn, (even_two_mul n).pow_abs] at this
  rw [← re_sum, ← Complex.exp_ofReal_mul_I_re, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans this
theorem exp_taylor (y : ℝ) (h : |y| ≤ 6) :
    exp y ≤ ∑ m ∈ range 12, y ^ m / m.factorial + y ^ 12 / (12 : ℕ).factorial * 2 := by
  have := Complex.exp_bound' (x := y) (n := 12)
    (by rw [Complex.norm_real, norm_eq_abs, div_le_iff₀ (by positivity)]; push_cast; linarith)
  have e : Complex.exp y - ∑ m ∈ range 12, (y : ℂ) ^ m / m.factorial =
    (exp y - ∑ m ∈ range 12, y ^ m / m.factorial : ℝ) := by push_cast; rfl
  rw [e, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs, (show Even 12 by decide).pow_abs] at this
  linarith [(abs_le.1 this).2]

theorem cos_chord_le (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    cos ((1 - t) * a + t * b) ≤ (1 - t) * cos a + t * cos b + (b - a) ^ 2 / 8 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => y * y / 2 + cos y) (y - sin y) y := fun y => by
    have := (((hasDerivAt_id' y).mul (hasDerivAt_id' y)).div_const 2).add (hasDerivAt_cos y)
    rw [show (1 * y + y * 1) / 2 + -sin y = y - sin y by ring] at this; exact this
  have hc : ConvexOn ℝ Set.univ fun y : ℝ => y * y / 2 + cos y := by
    refine Monotone.convexOn_univ_of_deriv (fun y => (hd y).differentiableAt) fun x y hxy => ?_
    rw [(hd x).deriv, (hd y).deriv]
    have := (abs_le.1 (abs_sin_sub_sin_le y x)).2
    rw [abs_of_nonneg (sub_nonneg.2 hxy)] at this; linarith
  have := hc.2 (Set.mem_univ a) (Set.mem_univ b) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul] at this
  nlinarith [mul_nonneg (sq_nonneg (b - a)) (sq_nonneg (2 * t - 1))]
theorem le_cos_chord (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * cos a + t * cos b - (b - a) ^ 2 / 8 ≤ cos ((1 - t) * a + t * b) := by
  have := cos_chord_le (a + π) (b + π) t h0 h1
  rw [show (1 - t) * (a + π) + t * (b + π) = (1 - t) * a + t * b + π by ring, cos_add_pi, cos_add_pi, cos_add_pi] at this
  nlinarith

theorem psi_neg (x : ℝ) : unitTransform (-x) = unitTransform x := by simp only [unitTransform, neg_mul, cos_neg]
theorem psi_per (x : ℝ) (n : ℤ) : unitTransform (x + n * (2 * π)) = unitTransform x := by
  refine congrArg uniformMean (funext fun φ => ?_)
  rw [← cos_add_int_mul_two_pi (x * unitValue φ) (n * unitValue φ)]; congr 1; push_cast; ring
theorem psi_abs (x : ℝ) : |unitTransform x| ≤ 1 :=
  abs_le.2 ⟨(mean_const _).symm.le.trans (mean_mono fun _ => neg_one_le_cos _),
    (mean_mono fun _ => cos_le_one _).trans (mean_const _).le⟩
theorem mean_sq : uniformMean (fun φ => (unitValue φ : ℝ) ^ 2) = 6265510 / 769 := by
  rw [mean_pow, mom_eq 2 (by norm_num)]; norm_num [moms]
theorem psi_chord (a b t B : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : |unitTransform a| ≤ B) (hb : |unitTransform b| ≤ B) :
    |unitTransform ((1 - t) * a + t * b)| ≤ B + (b - a) ^ 2 / 8 * (6265510 / 769) := by
  have up : unitTransform ((1 - t) * a + t * b) ≤ (1 - t) * unitTransform a + t * unitTransform b + (b - a) ^ 2 / 8 * (6265510 / 769) := by
    rw [← mean_sq, unitTransform, unitTransform, unitTransform, ← mean_mul, ← mean_mul, ← mean_mul, ← mean_add, ← mean_add]
    refine mean_mono fun φ => ?_
    convert cos_chord_le (a * unitValue φ) (b * unitValue φ) t h0 h1 using 2 <;> ring
  have lo : (1 - t) * unitTransform a + t * unitTransform b + -((b - a) ^ 2 / 8) * (6265510 / 769) ≤ unitTransform ((1 - t) * a + t * b) := by
    rw [← mean_sq, unitTransform, unitTransform, unitTransform, ← mean_mul, ← mean_mul, ← mean_mul, ← mean_add, ← mean_add]
    refine mean_mono fun φ => ?_
    convert le_cos_chord (a * unitValue φ) (b * unitValue φ) t h0 h1 using 1
    · ring
    · congr 1; ring
  obtain ⟨a1, a2⟩ := abs_le.1 ha; obtain ⟨b1, b2⟩ := abs_le.1 hb
  have h2 := sub_nonneg.2 h1
  exact abs_le.2 ⟨by nlinarith [mul_nonneg h2 (sub_nonneg.2 a1), mul_nonneg h0 (sub_nonneg.2 b1)],
    by nlinarith [mul_nonneg h2 (sub_nonneg.2 a2), mul_nonneg h0 (sub_nonneg.2 b2)]⟩

def part (rows : List (ℕ × ℕ)) (x : ℝ) : ℝ := 33 + 2 * (rows.map fun r => r.1 * cos (x * r.2)).sum
theorem wsum_cos (rows : List (ℕ × ℕ)) (x : ℝ) : wsum (fun v => cos (x * v)) (signed rows) = part rows x := by
  rw [wsum_signed, part, ← List.sum_map_mul_left]
  simp only [Int.cast_zero, mul_zero, cos_zero, Int.cast_neg, mul_neg, cos_neg, Int.cast_natCast, mul_one]
  congr 3; funext r; ring
theorem wsum_sin (rows : List (ℕ × ℕ)) (x : ℝ) : wsum (fun v => sin (x * v)) (signed rows) = 0 := by
  rw [wsum_signed]; simp
theorem psi_eq (x : ℝ) : unitTransform x = part rowsA x * part rowsB x / 769 ^ 2 := by
  rw [unitTransform, uniformMean, card_pair, Fintype.sum_prod_type]
  simp only [unitValue, Int.cast_add, mul_add, cos_add, sum_sub_distrib, ← mul_sum, ← sum_mul]
  rw [sumA fun v => cos (x * v), sumB fun v => cos (x * v), sumA fun v => sin (x * v), wsum_cos, wsum_cos, wsum_sin]
  ring
end Graupel.Proof.Head.Cov
