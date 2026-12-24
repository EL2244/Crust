import Ogive.Proof.Integers.Lane
import Rime.Proof.Figures.Samp
import Common.Tools.GaussConv
import Common.Tools.Renyi
/-! # A value at the order 2^15, and a pad value from four Gaussians -/
noncomputable section
namespace Ogive.Ints
open Classical Finset Function Common Common.Gauss Real
open scoped ENNReal
open Rime.Lemmas.Sampler
namespace Score

theorem unit_pos : 0 < unit := by unfold unit; positivity
theorem unit_le : unit ≤ 1 / 2 ^ 92 := by
  rw [one_div, ← rpow_natCast, ← rpow_neg (by norm_num)]
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

theorem le_exp_sub {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 0.002) : 1 + x ≤ exp (x - 0.498 * x ^ 2) := by
  rcases le_total 0 x with h | h
  · refine le_trans ?_ (quadratic_le_exp_of_nonneg (by nlinarith))
    have : 0.996 ≤ (1 - 0.498 * x) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg x)]
  rcases h0.eq_or_lt with rfl | h0
  · simpa using (exp_pos _).le
  have s := sum_le_hasSum (range 2) (fun i _ => div_nonneg (pow_nonneg (neg_nonneg.2 h) _) (by positivity))
    (hasSum_pow_div_log_of_abs_lt_one (x := -x) (abs_lt.2 ⟨by linarith, by linarith⟩))
  simp only [sum_range_succ, range_zero, sum_empty, sub_neg_eq_add] at s
  rw [← log_le_iff_le_exp (by linarith)]
  norm_num at s
  nlinarith [sq_nonneg x]

/-- The square of r^a - 1 against the gap in Bernoulli's inequality. -/
theorem gap {r : ℝ} (h0 : 0 ≤ r) (h1 : r ^ 16384 ≤ 1.002) : (r ^ 16384 - 1) ^ 2 ≤ 2.02 * (r ^ 16384 - 1 - 16384 * (r - 1)) := by
  have s0 := pow_nonneg h0 16384
  have e := le_exp_sub (x := r ^ 16384 - 1) (by linarith) (by linarith)
  generalize hx : r ^ 16384 - 1 = x at *
  have x0 : -1 ≤ x := by linarith
  have x1 : x ≤ 0.002 := by linarith
  set z := x - 0.498 * x ^ 2 with hz
  have z2 : z ^ 2 ≤ 2.25 * x ^ 2 := by
    have : (1 - 0.498 * x) ^ 2 ≤ 2.25 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg x)]
  have r1 : r ≤ exp (z / 16384) := by
    refine le_of_pow_le_pow_left₀ (n := 16384) (by norm_num) (exp_pos _).le ?_
    rw [← exp_nat_mul, show ((16384 : ℕ) : ℝ) * (z / 16384) = z by push_cast; ring]
    linarith
  have b := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := z / 16384) (abs_le.2 ⟨by nlinarith, by nlinarith⟩))).2
  nlinarith

theorem term {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 < Q) (n : ℕ) :
    ENNReal.ofReal P ^ (n : ℝ) / .ofReal Q ^ ((n : ℝ) - 1) = .ofReal (Q * (P / Q) ^ n) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hP n.cast_nonneg, ENNReal.ofReal_rpow_of_pos hQ, ← ENNReal.ofReal_div_of_pos (by positivity),
    rpow_sub_one hQ.ne', rpow_natCast, rpow_natCast, div_pow]
  congr 1; field_simp

/-- The order 2^15 from the order 2^14, under a bound on the ratio of masses. -/
theorem double {β : Type} {p q : PMF β} (hq : ∀ x, q x ≠ 0) (h : RatioLe (.ofReal (1 + 1 / 2 ^ 23)) p q) :
    renyi (2 ^ 15) p q + .ofReal 3.02 ≤ .ofReal 4.02 * renyi (2 ^ 14) p q := by
  have point (x) : p x ^ (2 ^ 15 : ℝ) / q x ^ ((2 ^ 15 : ℝ) - 1) + .ofReal 3.02 * q x + .ofReal (2.02 * 16384) * p x ≤
      .ofReal 4.02 * (p x ^ (2 ^ 14 : ℝ) / q x ^ ((2 ^ 14 : ℝ) - 1)) + .ofReal (2.02 * 16384) * q x := by
    have hQ : 0 < (q x).toReal := ENNReal.toReal_pos (hq x) (q.apply_ne_top x)
    have hP : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    have l := h.apply_toReal_le (by norm_num) x
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), ← ENNReal.ofReal_toReal (q.apply_ne_top x)]
    generalize (p x).toReal = P at *
    generalize (q x).toReal = Q at *
    rw [show (2 ^ 15 : ℝ) = (16384 * 2 : ℕ) by norm_num, show (2 ^ 14 : ℝ) = (16384 : ℕ) by norm_num, term hP hQ, term hP hQ, pow_mul]
    obtain ⟨r, rfl⟩ : ∃ r, P = Q * r := ⟨P / Q, by field_simp⟩
    have r0 : 0 ≤ r := nonneg_of_mul_nonneg_right hP hQ
    have r1 : r ≤ exp (1 / 2 ^ 23) := by nlinarith [add_one_le_exp (1 / 2 ^ 23 : ℝ)]
    have r2 : r ^ 16384 ≤ 1.002 := by
      refine (pow_le_pow_left₀ r0 r1 _).trans ?_
      rw [← exp_nat_mul]
      have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := (16384 : ℕ) * (1 / 2 ^ 23)) (by norm_num))).2
      exact (sub_le_iff_le_add.1 (sub_le_iff_le_add.1 this)).trans (by norm_num)
    have g := mul_le_mul_of_nonneg_left (gap r0 r2) hQ.le
    have s0 := pow_nonneg r0 16384
    rw [mul_div_cancel_left₀ _ hQ.ne']
    generalize r ^ 16384 = s at *
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have s := ENNReal.tsum_le_tsum point
  simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, p.tsum_coe, q.tsum_coe, mul_one] at s
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 s

theorem gauss_pad (y : ℤ) : gauss √(2 ^ 31) 0 y = .ofReal (DV (2 ^ 31) 1 y) := by
  rw [← Rime.Constants.gauss_DV (by norm_num), show ((2 ^ 31 : ℕ) : ℝ) / (1 : ℕ) = 2 ^ 31 by norm_num]
theorem lane_close : SampClose (2 ^ 31) 1 16384 unit (2 ^ (-23 : ℝ)) := S.theoremS16384 _ _ one_pos (by norm_num) (by norm_num)
/-- A value at the order 2^14. -/
theorem lane_order : renyi (2 ^ 14) (lane padTable) (gauss √(2 ^ 31)) ≤ .ofReal (exp ((2 ^ 14 - 1) * unit)) := by
  rw [show (2 ^ 14 : ℝ) = 16384 by norm_num]
  have m : ∀ y, lane padTable y = .ofReal (PV (blk (2 ^ 31) 1) y) := laneMass _
  simpa only [renyi, Sa, m, gauss_pad] using lane_close.1

theorem ς_sq : ς ^ 2 = 2 ^ 31 * (1 + 2 ^ 28 + 2 ^ 56 + 2 ^ 84) := sq_sqrt (by norm_num)
theorem ς_pos : 0 < ς := sqrt_pos.2 (by norm_num)
theorem band_two : (1 + delta 2) / (1 - delta 2) ≤ 1 + 1 / 2 ^ 110 := by
  have d : delta 2 ≤ 1 / 2 ^ 112 := delta_two_le.trans (by
    rw [one_div, ← rpow_natCast, ← rpow_neg (by norm_num)]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  rw [div_le_iff₀ (by linarith [delta_lt_one (a := 2) (by norm_num)])]; nlinarith

/-- One step of the ladder of weights. -/
theorem join_step {b c : ℝ} (hb : 2 ^ 31 ≤ b) (hc : c = 2 ^ 31 + 2 ^ 28 * b) :
    RatioLe (.ofReal (1 + 1 / 2 ^ 110)) (conv (gauss √(2 ^ 31)) ((gauss √b).map ((2 ^ 14 : ℤ) * ·))) (gauss √c) := by
  have b0 : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have c0 : 0 < c := by rw [hc]; positivity
  have := (conv_gauss_scaled (α := 2) (a := √(2 ^ 31)) (by positivity) (sqrt_pos.2 b0) (sqrt_pos.2 c0) (2 ^ 14)
    (by rw [sq_sqrt c0.le, sq_sqrt b0.le, sq_sqrt (by norm_num), hc]; norm_num) (by norm_num)
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, sq_sqrt c0.le, sq_sqrt b0.le, sq_sqrt (by norm_num), hc]; nlinarith) (by positivity)).2 0 0).1
  simp only [mul_zero, add_zero] at this
  exact this.mono (ENNReal.ofReal_le_ofReal band_two)
end Score
open Score

theorem padOrder : PadOrder := by
  have u0 := unit_pos
  have u1 := unit_le
  have d := double (p := lane padTable) (q := gauss √(2 ^ 31)) (fun x => (gauss_pos (by positivity) 0 x).ne') fun y => by
    rw [laneMass, gauss_pad, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal ((lane_close.2 y).trans_eq (by norm_num))
  refine (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (d.trans ((mul_le_mul_right lane_order _).trans ?_))
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (exp_pos _).le (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := (2 ^ 14 - 1) * unit) (abs_le.2 ⟨by linarith, by linarith⟩))).2
  have b := add_one_le_exp ((2 ^ 15 - 1) * (2.01 * unit))
  generalize exp ((2 ^ 14 - 1) * unit) = E, exp ((2 ^ 15 - 1) * (2.01 * unit)) = F at *
  nlinarith [mul_le_mul_of_nonneg_left u1 u0.le]

theorem padJoin : PadJoin := by
  let step (p q : PMF ℤ) := conv p (q.map ((2 ^ 14 : ℤ) * ·))
  have shape (p : PMF ℤ) : padOf p = step p (step p (step p p)) := ext_mean fun φ => by
    simp only [padOf, step, conv, each, mean_map, mean_map', mean_bind', mean_pure']
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun c => congrArg _ (funext fun d => congrArg φ ?_))))
    change a + 2 ^ 14 * b + 2 ^ 28 * c + 2 ^ 42 * d = _; ring
  have one := join_step le_rfl rfl
  have two := ((RatioLe.refl _).conv (one.map _)).trans (join_step (by norm_num) rfl)
  have three := ((RatioLe.refl _).conv (two.map _)).trans (join_step (c := 2 ^ 31 * (1 + 2 ^ 28 + 2 ^ 56 + 2 ^ 84)) (by norm_num) (by norm_num))
  rw [PadJoin, shape]
  refine three.mono ?_
  rw [one_mul, one_mul, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end Ogive.Ints
