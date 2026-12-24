import Ml87.Glaze.Centred.Game.Proof.Fixed.Clenshaw
import Mathlib.Analysis.Complex.ExponentialBounds
-- A copy of `Glaze.Centred.Game.Proof.Fixed.KeepSeries` at the constants of ML-DSA-87.
/-! # The threshold that keeps a value of the rounding -/
noncomputable section
namespace Glaze.Game.Fixed
open Real Finset Nat Spec

/-- The first 30 terms of `exp(w/16)`, over `16²⁹ 29!`. -/
def expTerm (m : ℕ) : ℤ := 16 ^ (29 - m) * ((29)! / m ! : ℕ)

theorem keep_weight : weight (plus (times (16 ^ 29 * (29)!) keepTable) (times (-2 ^ 112) (ofPowers 4 (-7) ((List.range 30).map expTerm)))) ≤
    16 ^ 29 * (29)! * (71 * 2 ^ 30) := by decide +kernel

theorem exp_sum (w : ℝ) : ∑ m ∈ range 30, expTerm m * w ^ m = 16 ^ 29 * (29)! * ∑ m ∈ range 30, (w / 16) ^ m / m ! := by
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm : m ≤ 29 := by simpa [Nat.lt_succ_iff] using hm
  have : (16 : ℝ) ^ 29 = 16 ^ (29 - m) * 16 ^ m := by rw [← pow_add]; congr 1; omega
  rw [expTerm, Int.cast_mul, Int.cast_natCast, Nat.cast_div (factorial_dvd_factorial hm) (by positivity), this, div_pow]
  push_cast; field_simp

theorem keep_near {t : ℤ} (hx : |(t : ℝ) / 2 ^ 112| ≤ 1) :
    |(chebyshev keepTable t : ℝ) - 2 ^ 112 * exp (t / 2 ^ 112 / 2 - 7 / 16)| ≤ 9 * 2 ^ 33 := by
  have a := chebyshev_near keepTable hx
  have b := series_near _ _ _ _ keep_weight hx
  rw [series_ofPowers_range, exp_sum] at b
  rw [show keepTable.length = 16 from rfl] at a
  generalize (t : ℝ) / 2 ^ 112 = x at *
  have x' := abs_le.1 hx
  have u : |x / 2 - 7 / 16| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have e := exp_bound u (n := 30) (by norm_num)
  have e' : |x / 2 - 7 / 16| ^ 30 * ((succ 30 : ℕ) / ((30)! * (30 : ℕ))) ≤ (1 : ℝ) / 2 ^ 100 :=
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) u)).trans (by norm_num [factorial])
  rw [show (((4 : ℤ) : ℝ) * (2 * x) + ((-7 : ℤ) : ℝ)) / 16 = x / 2 - 7 / 16 by push_cast; ring] at b
  generalize ∑ m ∈ range 30, (x / 2 - 7 / 16) ^ m / (m ! : ℝ) = S at *
  generalize series _ _ = E at *
  have D : (0 : ℝ) < 16 ^ 29 * (29)! := by positivity
  have b' : |E - 2 ^ 112 * S| ≤ 71 * 2 ^ 30 := by
    refine le_of_mul_le_mul_left ?_ D
    rw [← abs_of_pos D, ← abs_mul, abs_of_pos D]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at b
    exact (congrArg abs (by ring)).trans_le b
  have := abs_le.1 a; have := abs_le.1 b'; have := abs_le.1 (e.trans e')
  push_cast at *
  rw [abs_le]; constructor <;> linarith

theorem share_ge : (2.45 : ℝ) / 2 ^ 64 ≤ 2 ^ (-62.7 : ℝ) := by
  have : (2.45 : ℝ) ≤ 2 ^ (1.3 : ℝ) := by
    refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (show 10 ≠ 0 by norm_num)).1 ?_
    rw [← rpow_natCast ((2 : ℝ) ^ (1.3 : ℝ)), ← rpow_mul (by norm_num), show (1.3 : ℝ) * (10 : ℕ) = (13 : ℕ) by norm_num, rpow_natCast]
    norm_num
  rw [show (-62.7 : ℝ) = 1.3 - (64 : ℕ) by norm_num, rpow_sub (by norm_num), rpow_natCast]
  gcongr

theorem exp_ge {x : ℝ} (h : -0.8755 ≤ x) : 0.41 ≤ exp x := by
  have a := add_one_le_exp (x + 1)
  have b := exp_one_lt_d9
  have c : exp (x + 1) = exp x * exp 1 := exp_add _ _
  have d := exp_pos x
  nlinarith

theorem keepSeries : KeepSeries := by
  intro c v hv
  have up : ⌊(c : ℝ) / 2 ^ 64 + 1 / 2⌋ = nearestUp c 64 := by
    rw [show (c : ℝ) / 2 ^ 64 + 1 / 2 = ((c + 2 ^ 63 : ℤ) : ℝ) / ((2 ^ 64 : ℕ) : ℝ) by push_cast; ring, Int.floor_div_natCast,
      Int.floor_intCast]
    rfl
  have ef : (c : ℝ) / 2 ^ 64 - nearestUp c 64 = ((c - nearestUp c 64 * 2 ^ 64 : ℤ) : ℝ) / 2 ^ 64 := by push_cast; ring
  have r1 : -2 ^ 63 ≤ c - nearestUp c 64 * 2 ^ 64 ∧ c - nearestUp c 64 * 2 ^ 64 ≤ 2 ^ 63 := by unfold nearestUp; omega
  simp only [up, ef, keep]
  generalize c - nearestUp c 64 * 2 ^ 64 = r at r1
  have rr : 0 ≤ r * r ∧ r * r ≤ 2 ^ 126 := ⟨mul_self_nonneg _, by nlinarith⟩
  have vr : -(224 * 2 ^ 63) ≤ v * r ∧ v * r ≤ 224 * 2 ^ 63 := by
    have := abs_le.1 ((abs_mul v r).trans_le (mul_le_mul hv (abs_le.2 r1) (abs_nonneg _) (by norm_num))); omega
  have ex : (2 * v * ((r : ℝ) / 2 ^ 64) - (r / 2 ^ 64) ^ 2 - 224) / 512 =
      (2 * ((v * r : ℤ) : ℝ) - ((r * r : ℤ) : ℝ) / 2 ^ 64) / 2 ^ 73 - 7 / 16 := by push_cast; ring
  rw [ex, mul_assoc 2 v r]
  generalize v * r = a at vr
  generalize r * r = b at rr
  have hs : -2 ^ 63 ≤ 2 ^ 64 * nearest b 64 - b ∧ 2 ^ 64 * nearest b 64 - b ≤ 2 ^ 63 := by
    rcases rr.1.eq_or_lt with rfl | p
    · simp [nearest]
    · rw [nearest, Int.sign_eq_one_of_pos p, abs_of_pos p]; omega
  generalize nearest b 64 = s at hs
  have a1 : -(224 * 2 ^ 63 : ℝ) ≤ a ∧ (a : ℝ) ≤ 224 * 2 ^ 63 := ⟨by exact_mod_cast vr.1, by exact_mod_cast vr.2⟩
  have b1 : (0 : ℝ) ≤ b ∧ (b : ℝ) ≤ 2 ^ 126 := ⟨by exact_mod_cast rr.1, by exact_mod_cast rr.2⟩
  have s1 : -(2 : ℝ) ^ 63 ≤ 2 ^ 64 * s - b ∧ 2 ^ 64 * (s : ℝ) - b ≤ 2 ^ 63 := ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
  have near := abs_le.1 (keep_near (t := (2 * a - s) * 2 ^ 40) (abs_le.2 (by push_cast; constructor <;> linarith)))
  generalize chebyshev keepTable ((2 * a - s) * 2 ^ 40) = K at near
  have k1 := abs_le.1 (floor_near K 48)
  generalize K / 2 ^ 48 = k at k1
  have split : (((2 * a - s) * 2 ^ 40 : ℤ) : ℝ) / 2 ^ 112 / 2 - 7 / 16 =
      ((2 * a - b / 2 ^ 64) / 2 ^ 73 - 7 / 16) + (b - 2 ^ 64 * s) / 2 ^ 137 := by push_cast; ring
  rw [split, exp_add] at near
  have E := exp_ge (x := (2 * a - b / 2 ^ 64) / 2 ^ 73 - 7 / 16) (by linarith)
  have d : |(b - 2 ^ 64 * s : ℝ) / 2 ^ 137| ≤ 1 / 2 ^ 74 := abs_le.2 ⟨by linarith, by linarith⟩
  have d' := abs_le.1 ((abs_exp_sub_one_le (d.trans (by norm_num))).trans (mul_le_mul_of_nonneg_left d (by norm_num)))
  generalize exp ((2 * a - b / 2 ^ 64) / 2 ^ 73 - 7 / 16) = X at near E
  generalize exp ((b - 2 ^ 64 * s : ℝ) / 2 ^ 137) = Y at near d'
  refine le_trans ?_ share_ge
  have X0 : 0 < X := by linarith
  rw [div_sub_one X0.ne', abs_div, abs_of_pos X0, div_le_iff₀ X0]
  have m1 := mul_le_mul_of_nonneg_left d'.1 X0.le
  have m2 := mul_le_mul_of_nonneg_left d'.2 X0.le
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end Glaze.Game.Fixed
