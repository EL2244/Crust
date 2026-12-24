import Ml87.Glaze.Joined.Proof.Ripple.Comb64
import Ml87.Glaze.Joined.Proof.Ripple.Lines
import Ml87.Glaze.Joined.Proof.Check.Rows
-- A copy of `Glaze.Joined.Proof.Ripple.Numbers` at the constants of ML-DSA-87.
/-! # The ripple in numbers -/
noncomputable section
namespace Glaze.Game.Joined.Rip
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
open Glaze.Game.Qty Glaze.Game.Joined.Check Glaze.Proof.Table
variable {L : Line}

namespace Num
/-! ## The program -/
/-- A lower bound on `e^(x/256)` on the scale `3³⁰`, and an upper bound on `e^-x`. -/
def base (x : ℚ) : ℕ := ⌊(∑ i ∈ range 10, (x / 256) ^ i / (i.factorial : ℚ)) * 3 ^ 30⌋₊
def expNeg (x : ℚ) : ℚ := forceQ x fun x => forceN (base x) fun s => mkRat ((3 ^ (30 * 256 + 150) / s ^ 256 + 1 : ℕ) : ℤ) (3 ^ 150)
def omegaQ (L : Line) : ℚ := max (1200 ^ 2 / ((12 * L.dev₂ ^ 2 - L.T' * L.cell ^ 2) / (12 * L.T') - 16 ^ 2)) (32 * 941 ^ 2 / (L.dev₁ ^ 2 / L.T' - 16 ^ 2))
/-- Lower bounds on `expo` and on the exponent of `front` at the frequency `k`, for bounds on `t` and `B` and the order `s`. -/
def expoQ (t B B' w D s : ℚ) (k : ℕ) : ℚ := forceQ ((k * 9.0647202837 * (t / (1 + t))) ^ 2) fun b => forceQ (1 + b * w ^ 2 + s * b * w * (1 - w)) fun d =>
  (k * 9.0647202836) ^ 2 / (2 * (1 + t) ^ 3) * (B ^ 2 * w / d + max (D ^ 2 - w * B' ^ 2) 0 / ((1 + b * s ^ 2 / (4 * (s - 1))) * d))
def frontQ (t w : ℚ) (k : ℕ) : ℚ := forceQ ((k * 9.0647202836 * (t / (1 + t))) ^ 2 * (2 * w - w ^ 2)) fun x => 257 / 4 * (2 * x / (x + 2))
def coefQ (L : Line) (k : ℕ) : ℚ :=
  if k < 64 then if L.comb = 64 then (Short.marks.getD k 0 + 47300) / 2 ^ 64 / 88.7255 else (bounds.getD k 0 + 47300) / 2 ^ 64 / 177.445 else 1
def total (L : Line) (s : ℚ) (gain : Bool) : ℚ :=
  forceQ (tOf L lnLo) fun t₀ => forceQ (tOf L lnHi) fun t => forceQ (lenOf L lnLo) fun B => forceQ (lenOf L lnHi) fun B' => forceQ (omegaQ L) fun w => forceQ s fun s =>
  2 * ((List.range 128).map fun k => coefQ L k * expNeg (L.fewest * ((if gain then frontQ t₀ w (k + 1) else 0) + expoQ t B B' w (L.reserve / 10 ^ 4) s (k + 1)))).sum +
    2 * 4096 * expNeg (L.fewest * expoQ t B B' w (L.reserve / 10 ^ 4) s 128)
def Small (L : Line) : Prop := total L 2 true ≤ 1.005 * (1.4142 / 2 ^ 41) ∧ total L (16 * (1 + tOf L lnHi)) false ≤ 1.62 / 2 ^ 35
theorem small0 : Small lines[0] := by unfold Small; decide +kernel
theorem small1 : Small lines[1] := by unfold Small; decide +kernel
theorem small2 : Small lines[2] := by unfold Small; decide +kernel
theorem small3 : Small lines[3] := by unfold Small; decide +kernel
theorem small4 : Small lines[4] := by unfold Small; decide +kernel
theorem small5 : Small lines[5] := by unfold Small; decide +kernel
theorem small6 : Small lines[6] := by unfold Small; decide +kernel
theorem small7 : Small lines[7] := by unfold Small; decide +kernel
theorem small8 : Small lines[8] := by unfold Small; decide +kernel
theorem small9 : Small lines[9] := by unfold Small; decide +kernel
theorem small10 : Small lines[10] := by unfold Small; decide +kernel
theorem small11 : Small lines[11] := by unfold Small; decide +kernel
theorem small12 : Small lines[12] := by unfold Small; decide +kernel
theorem small13 : Small lines[13] := by unfold Small; decide +kernel
theorem small14 : Small lines[14] := by unfold Small; decide +kernel
theorem small15 : Small lines[15] := by unfold Small; decide +kernel
theorem small16 : Small lines[16] := by unfold Small; decide +kernel
theorem small17 : Small lines[17] := by unfold Small; decide +kernel
theorem small18 : Small lines[18] := by unfold Small; decide +kernel
theorem small19 : Small lines[19] := by unfold Small; decide +kernel
theorem total_ok : ∀ L ∈ lines, total L 2 true ≤ 1.005 * (1.4142 / 2 ^ 41) ∧ total L (16 * (1 + tOf L lnHi)) false ≤ 1.62 / 2 ^ 35 := fun L h => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have n : i < 20 := hi
  interval_cases i
  exacts [small0, small1, small2, small3, small4, small5, small6, small7, small8, small9, small10, small11, small12, small13, small14, small15, small16, small17, small18, small19]

/-! ## The program bounds the reals -/
theorem le_expNeg {x : ℝ} {q : ℚ} (h : q ≤ x) (q0 : (0 : ℝ) ≤ q) : exp (-x) ≤ expNeg q := by
  have q0' : 0 ≤ q := by exact_mod_cast q0
  have one : (1 : ℚ) ≤ ∑ i ∈ range 10, (q / 256) ^ i / (i.factorial : ℚ) := by
    rw [sum_range_succ']
    simpa using sum_nonneg fun i _ => by positivity
  have b0 : 0 < base q := Nat.floor_pos.2 (le_trans (by norm_num) (mul_le_mul_of_nonneg_right one (by positivity)))
  have b0' : (0 : ℝ) < base q := Nat.cast_pos.2 b0
  have b1 : (base q : ℝ) / 3 ^ 30 ≤ exp (x / 256) := by
    have a : (base q : ℚ) ≤ (∑ i ∈ range 10, (q / 256) ^ i / (i.factorial : ℚ)) * 3 ^ 30 := Nat.floor_le (by positivity)
    have a' : (base q : ℝ) ≤ (∑ i ∈ range 10, ((q : ℝ) / 256) ^ i / (i.factorial : ℝ)) * 3 ^ 30 := by exact_mod_cast a
    rw [div_le_iff₀ (by positivity)]
    refine a'.trans (mul_le_mul_of_nonneg_right ((Real.sum_le_exp_of_nonneg (by positivity) 10).trans (exp_le_exp.2 (by linarith))) (by positivity))
  have e : exp (-x) ≤ (3 ^ 30 / base q : ℝ) ^ 256 := by
    rw [show -x = (256 : ℕ) * -(x / 256) by push_cast; ring, exp_nat_mul]
    refine pow_le_pow_left₀ (exp_pos _).le ?_ _
    rw [exp_neg, ← inv_div (base q : ℝ)]
    exact inv_anti₀ (by positivity) b1
  refine e.trans ?_
  rw [expNeg, forceQ_eq, forceN_eq, Rat.mkRat_eq_div]
  have := Nat.lt_floor_add_one (((3 ^ (30 * 256 + 150) : ℕ) : ℝ) / ((base q ^ 256 : ℕ) : ℝ))
  rw [Nat.floor_div_eq_div] at this
  generalize 3 ^ (30 * 256 + 150) / base q ^ 256 = y at this ⊢
  rw [Nat.cast_pow, Nat.cast_pow, pow_add, pow_mul, Nat.cast_ofNat] at this
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ (by positivity), div_pow, div_mul_eq_mul_div, Nat.cast_add,
    Nat.cast_one]
  exact this.le
theorem omega_cast (h : L ∈ lines) : omega L = omegaQ L := by
  obtain ⟨t, -, -, -, ⟨-, d2⟩, -⟩ := lines_nat L h
  have T : (0 : ℝ) < L.T' := Nat.cast_pos.2 t.1
  have d2 : (12 * 3800 ^ 2 + L.cell ^ 2 : ℝ) * L.T' ≤ 12 * L.dev₂ ^ 2 := by exact_mod_cast d2
  obtain ⟨e1, e2⟩ := dev_squares (L := L) T (by nlinarith)
  rw [omega_eq (lineFacts h).dev, e1, e2, omegaQ]; push_cast; rfl
theorem coef_le (L : Line) (k : ℕ) : coef L (k + 1) ≤ coefQ L k := by
  unfold coefQ
  split_ifs with a b
  · rw [coef, if_pos b]; push_cast; exact Short.coeff_le a
  · rw [coef, if_neg b]; push_cast; exact coeff_le a
  · rw [Rat.cast_one]; exact (coef_mem L _).2
theorem slope_mono {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
theorem expoQ_le (h : L ∈ lines) {s : ℝ} {q : ℚ} (s2 : 2 ≤ s) (hs : s ≤ q) (k : ℕ) :
    (0 : ℝ) ≤ expoQ (tOf L lnHi) (lenOf L lnLo) (lenOf L lnHi) (omegaQ L) (L.reserve / 10 ^ 4) q k ∧
    (expoQ (tOf L lnHi) (lenOf L lnLo) (lenOf L lnHi) (omegaQ L) (L.reserve / 10 ^ 4) q k : ℝ) ≤ expo L s (freq k) := by
  obtain ⟨w0, w1⟩ := (lineFacts h).omega
  obtain ⟨f0, f1⟩ := freq_mem
  have t0 := t_nonneg L; have t1 := (t_mem L).2
  obtain ⟨B0, B1⟩ := B_mem h
  have B2 := lenOf_nonneg h
  have sl := slope_mono t0 t1
  have sl0 : 0 ≤ L.t / (1 + L.t) := by positivity
  simp only [expoQ, forceQ_eq, expo, bee, freq_eq]
  push_cast
  rw [← omega_cast h]
  generalize omega L = w at *
  generalize (tOf L lnHi : ℝ) = t' at *
  generalize (lenOf L lnLo : ℝ) = B at *
  generalize (lenOf L lnHi : ℝ) = B' at *
  generalize (q : ℝ) = s' at *
  have hb : (k * (2 * π / log 2) * (L.t / (1 + L.t))) ^ 2 ≤ (k * 9.0647202837 * (t' / (1 + t'))) ^ 2 := by gcongr
  have b0 : 0 ≤ (k * (2 * π / log 2) * (L.t / (1 + L.t))) ^ 2 := sq_nonneg _
  generalize (k * (2 * π / log 2) * (L.t / (1 + L.t))) ^ 2 = b at *
  generalize (k * 9.0647202837 * (t' / (1 + t'))) ^ 2 = b' at *
  have w2 : 0 ≤ 1 - w := by linarith
  have w3 : 0 ≤ w := by linarith
  have s0 : 0 ≤ s := by linarith
  have s1 : 0 < s - 1 := by linarith
  have s1' : 0 < s' - 1 := by linarith
  have s0' : 0 ≤ s' := by linarith
  have b0' : 0 ≤ b' := by linarith
  have t2 : 0 ≤ t' := by linarith
  have top : b * s ^ 2 / (4 * (s - 1)) ≤ b' * s' ^ 2 / (4 * (s' - 1)) := by
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul hb ?_ (by positivity) b0'
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (show 0 ≤ (s - 1) * (s' - 1) - 1 by nlinarith)]
  have top0 : 0 ≤ b * s ^ 2 / (4 * (s - 1)) := by positivity
  have B3 : 0 ≤ L.B := by linarith
  refine ⟨by positivity, ?_⟩
  gcongr
theorem front_le (h : L ∈ lines) (k : ℕ) : (0 : ℝ) ≤ frontQ (tOf L lnLo) (omegaQ L) k ∧ front L (freq k) ≤ exp (-frontQ (tOf L lnLo) (omegaQ L) k) := by
  obtain ⟨w0, w1⟩ := (lineFacts h).omega
  obtain ⟨f0, f1⟩ := freq_mem
  have t0 := tOf_nonneg L
  have sl := slope_mono t0 (t_mem L).1
  have sl0 : (0 : ℝ) ≤ tOf L lnLo / (1 + tOf L lnLo) := by positivity
  simp only [frontQ, forceQ_eq, front, bee, freq_eq]
  push_cast
  rw [← omega_cast h]
  have w2 : 0 ≤ 2 * omega L - omega L ^ 2 := by nlinarith
  have hx : (k * 9.0647202836 * ((tOf L lnLo : ℝ) / (1 + tOf L lnLo))) ^ 2 * (2 * omega L - omega L ^ 2) ≤
      (k * (2 * π / log 2) * (L.t / (1 + L.t))) ^ 2 * (2 * omega L - omega L ^ 2) := by gcongr
  have x0 : 0 ≤ (k * 9.0647202836 * ((tOf L lnLo : ℝ) / (1 + tOf L lnLo))) ^ 2 * (2 * omega L - omega L ^ 2) := by positivity
  generalize (k * 9.0647202836 * ((tOf L lnLo : ℝ) / (1 + tOf L lnLo))) ^ 2 * (2 * omega L - omega L ^ 2) = x at *
  generalize (k * (2 * π / log 2) * (L.t / (1 + L.t))) ^ 2 * (2 * omega L - omega L ^ 2) = y at *
  refine ⟨by positivity, ?_⟩
  have l := (le_log_one_add_of_nonneg x0).trans (log_le_log (by linarith) (show 1 + x ≤ 1 + y by linarith))
  have p : 0 < 1 + y := by linarith
  rw [← exp_log (sqrt_pos.2 (sqrt_pos.2 p)), ← exp_neg, ← exp_nat_mul, log_sqrt (sqrt_nonneg _), log_sqrt p.le]
  refine exp_le_exp.2 ?_
  push_cast; linarith
theorem le_total (h : L ∈ lines) {s : ℝ} {q : ℚ} (s2 : 2 ≤ s) (hs : s ≤ q) (gain : Bool) :
    2 * ∑ k ∈ range 128, coef L (k + 1) * ((if gain then front L (freq (k + 1)) else 1) * exp (-expo L s (freq (k + 1)))) ^ L.fewest +
      2 * 4096 * exp (-expo L s (freq 128)) ^ L.fewest ≤ total L q gain := by
  simp only [total, forceQ_eq]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  push_cast [-Nat.cast_add]
  have n0 : (0 : ℝ) ≤ L.fewest := Nat.cast_nonneg _
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => mul_le_mul (coef_le L k) ?_ ?_ ((coef_mem L _).1.trans (coef_le L k))) (by norm_num))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · obtain ⟨e0, e1⟩ := expoQ_le h s2 hs (k + 1)
    obtain ⟨g0, g1⟩ := front_le h (k + 1)
    rw [show ((k + 1 : ℕ) : ℤ) = k + 1 by push_cast; rfl] at e1 g1
    cases gain
    · simp only [Bool.false_eq_true, if_false, one_mul, zero_add]
      rw [← exp_nat_mul, mul_neg]
      exact le_expNeg (by push_cast; exact mul_le_mul_of_nonneg_left e1 n0) (by push_cast; exact mul_nonneg n0 e0)
    · simp only [if_true]
      refine (pow_le_pow_left₀ (by unfold front; positivity) (mul_le_mul_of_nonneg_right g1 (exp_pos _).le) _).trans ?_
      rw [← exp_add, ← exp_nat_mul, ← neg_add, mul_neg]
      exact le_expNeg (by push_cast; exact mul_le_mul_of_nonneg_left (by linarith) n0) (by push_cast; exact mul_nonneg n0 (add_nonneg g0 e0))
  · split_ifs
    · unfold front; positivity
    · positivity
  · obtain ⟨e0, e1⟩ := expoQ_le h s2 hs 128
    rw [← exp_nat_mul, mul_neg]
    exact le_expNeg (by push_cast; exact mul_le_mul_of_nonneg_left e1 n0) (by push_cast; exact mul_nonneg n0 e0)
end Num
open Num

theorem second (h : L ∈ lines) : 2 * ∑ k ∈ range 128, coef L (k + 1) * (front L (freq (k + 1)) * exp (-expo L 2 (freq (k + 1)))) ^ L.fewest +
    2 * 4096 * exp (-expo L 2 (freq 128)) ^ L.fewest ≤ 1.005 * 2 ^ (-40.5 : ℝ) := by
  have a := le_total h (s := 2) (q := 2) le_rfl (by norm_num) true
  have b : (Num.total L 2 true : ℝ) ≤ 1.005 * (1.4142 / 2 ^ 41) := (Rat.cast_le.2 (total_ok L h).1).trans_eq (by norm_num)
  simp only [if_true] at a
  linarith [Short.root_le]
theorem sixteenth (h : L ∈ lines) : 2 * ∑ k ∈ range 128, coef L (k + 1) * exp (-expo L (16 * (1 + L.t)) (freq (k + 1))) ^ L.fewest +
    2 * 4096 * exp (-expo L (16 * (1 + L.t)) (freq 128)) ^ L.fewest ≤ 2 ^ (-34.3 : ℝ) := by
  have a := le_total h (s := 16 * (1 + L.t)) (q := 16 * (1 + tOf L lnHi)) (by linarith [t_nonneg L]) (by push_cast; linarith [(t_mem L).2]) false
  have b : (Num.total L (16 * (1 + tOf L lnHi)) false : ℝ) ≤ 1.62 / 2 ^ 35 := (Rat.cast_le.2 (total_ok L h).2).trans_eq (by norm_num)
  simp only [Bool.false_eq_true, if_false, one_mul] at a
  refine a.trans (b.trans ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 10 ≠ 0 by norm_num)).1 ?_))
  rw [← rpow_natCast ((2 : ℝ) ^ (-34.3 : ℝ)), ← rpow_mul two_pos.le, show (-34.3 : ℝ) * (10 : ℕ) = -(343 : ℕ) by norm_num, rpow_neg two_pos.le, rpow_natCast,
    show 343 = 200 + 143 from rfl, pow_add]
  norm_num
/-- The tilted covariances stay above `ω² Σ`. -/
theorem narrow (h : L ∈ lines) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ freq 128) : (1 + 8 * (1 + L.t) * √(bee L φ)) * omega L < 1 := by
  obtain ⟨w0, w1⟩ := (lineFacts h).omega
  obtain ⟨t0, t1⟩ := (lineFacts h).t
  have f : φ ≤ 1161 := h1.trans (by rw [show (128 : ℤ) = (128 : ℕ) by rfl, freq_eq]; push_cast; linarith [freq_mem.2])
  have p : 0 < 1 + L.t := by linarith
  rw [bee, sqrt_sq (mul_nonneg h0 (div_nonneg (by linarith) p.le)), show 8 * (1 + L.t) * (φ * (L.t / (1 + L.t))) = 8 * (φ * L.t) by field_simp]
  have : φ * L.t ≤ 1161 * 0.0012 := mul_le_mul f t1 (by linarith) (by norm_num)
  have : 0 ≤ φ * L.t := mul_nonneg h0 (by linarith)
  nlinarith

end Glaze.Game.Joined.Rip
