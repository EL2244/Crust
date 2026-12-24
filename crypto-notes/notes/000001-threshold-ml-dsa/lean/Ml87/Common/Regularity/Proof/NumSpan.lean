import Ml87.Common.Regularity.Proof.Plan
-- A copy of `Common.Regularity.Proof.NumSpan` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The character sum of an interval -/

noncomputable section
namespace Common.Regularity.Num
open Classical Finset Real

/-- The angle of a frequency of size n. -/
def ang (n : ℕ) : ℝ := π * n / 8380417

theorem size_le (x : Fq) : x.valMinAbs.natAbs ≤ 4190208 := ZMod.natAbs_valMinAbs_le x

theorem size_eq_zero {x : Fq} (h : x.valMinAbs.natAbs = 0) : x = 0 :=
  (ZMod.valMinAbs_eq_zero x).1 (Int.natAbs_eq_zero.1 h)

theorem norm_char (x : Fq) : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

theorem norm_char_int (k : ℤ) : ‖(ZMod.stdAddChar (k : Fq) : ℂ) - 1‖ = 2 * |sin (π * k / 8380417)| := by
  have e : 2 * π * Complex.I * k / (q : ℕ) = Complex.I * ((2 * π * k / 8380417 : ℝ) : ℂ) := by
    simp only [q]; push_cast; ring
  rw [ZMod.stdAddChar_coe, e, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  congr 3
  ring

theorem norm_char_pow (x : Fq) (m : ℕ) :
    ‖(ZMod.stdAddChar x : ℂ) ^ m - 1‖ = 2 * |sin (ang x.valMinAbs.natAbs * m)| := by
  have e : m • x = ((x.valMinAbs * m : ℤ) : Fq) := by
    rw [Int.cast_mul, ZMod.coe_valMinAbs, Int.cast_natCast, nsmul_eq_mul, mul_comm]
  rw [← AddChar.map_nsmul_eq_pow, e, norm_char_int, ang, Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, Int.cast_natCast]
  rcases abs_choice (x.valMinAbs : ℝ) with h | h <;> rw [h]
  · congr 3; ring
  · rw [← abs_neg, ← sin_neg]; congr 3; ring

theorem hat_span (a : ℤ) {w : ℕ} (hw : w ≤ q) (x : Fq) :
    hat (span a w) x = ZMod.stdAddChar (x * (a : Fq)) * ∑ j ∈ range w, (ZMod.stdAddChar x : ℂ) ^ j := by
  rw [hat, span, sum_image (span_injOn a hw), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
  congr 1
  rw [nsmul_eq_mul]; push_cast; ring

theorem ang_nonneg (n : ℕ) : 0 ≤ ang n := by unfold ang; positivity

theorem ang_le {n : ℕ} (hn : n ≤ 4190208) : ang n ≤ π / 2 := by
  have : (n : ℝ) ≤ 4190208 := by exact_mod_cast hn
  unfold ang
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [pi_pos]

/-- The sine of the angle is at least 2 n/q. -/
theorem sin_ang_ge {n : ℕ} (hn : n ≤ 4190208) : 2 * n / 8380417 ≤ sin (ang n) := by
  refine le_trans (le_of_eq ?_) (mul_le_sin (ang_nonneg n) (ang_le hn))
  unfold ang
  field_simp

theorem norm_hat_span (a : ℤ) {w : ℕ} (hw : w ≤ q) (x : Fq) :
    ‖hat (span a w) x‖ * sin (ang x.valMinAbs.natAbs) = |sin (ang x.valMinAbs.natAbs * w)| := by
  have h1 := norm_char_pow x 1
  have hs : 0 ≤ sin (ang x.valMinAbs.natAbs) := le_trans (by positivity) (sin_ang_ge (size_le x))
  rw [pow_one, Nat.cast_one, mul_one, abs_of_nonneg hs] at h1
  have h := congrArg norm (geom_sum_mul (ZMod.stdAddChar x : ℂ) w)
  rw [norm_mul, h1, norm_char_pow] at h
  rw [hat_span a hw, norm_mul, norm_char, one_mul]
  linarith

theorem norm_hat_le_card (S : Finset Fq) (x : Fq) : ‖hat S x‖ ≤ #S := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp only [norm_char, sum_const, nsmul_eq_mul, mul_one]

theorem norm_hat_span_mul_le (a : ℤ) {w : ℕ} (hw : w ≤ q) (x : Fq) :
    ‖hat (span a w) x‖ * sin (ang x.valMinAbs.natAbs) ≤ 1 :=
  (norm_hat_span a hw x).trans_le (abs_sin_le_one _)

end Common.Regularity.Num
