import Graupel.Adaptive.Keygen.Statement.BackCosts
import Graupel.Adaptive.Keygen.Proof.Back.Rises
import Graupel.Adaptive.Keygen.Proof.Figures
/-! # The way back: the figures of the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Real Finset Common Graupel.Proof.Two.Flood
open Graupel.Keygen.Whole (checks price)
namespace Size

/-! ## Powers of 2 -/
def poly (f : ℝ) : ℝ := 1 + 0.6931471 * f + (0.6931471 * f) ^ 2 / 2 + (0.6931471 * f) ^ 3 / 6 + (0.6931471 * f) ^ 4 / 24
theorem poly_le {f : ℝ} (f0 : 0 ≤ f) : poly f ≤ 2 ^ f := by
  have := sum_le_exp_of_nonneg (x := 0.6931471 * f) (by positivity) 5
  rw [rpow_def_of_pos two_pos]
  refine le_trans (le_of_eq ?_) (this.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [log_two_gt_d9]) f0)))
  simp only [poly, sum_range_succ, sum_range_zero, Nat.factorial]
  norm_num
theorem under {x : ℝ} (i : ℤ) (f : ℝ) (f0 : 0 ≤ f) (e : x = i + f) : 2 ^ i * poly f ≤ 2 ^ x := by
  rw [e, rpow_add two_pos, rpow_intCast]; exact mul_le_mul_of_nonneg_left (poly_le f0) (by positivity)
theorem above {x w : ℝ} (i : ℤ) (f : ℝ) (f0 : 0 ≤ f) (e : x ≤ i - f) (w0 : 0 ≤ w) (l : 2 ^ i ≤ w * poly f) : 2 ^ x ≤ w := by
  refine (rpow_le_rpow_of_exponent_le one_le_two e).trans ?_
  rw [rpow_sub two_pos, rpow_intCast, div_le_iff₀ (by positivity)]
  exact l.trans (mul_le_mul_of_nonneg_left (poly_le f0) w0)
theorem step {x θ w : ℝ} (i : ℤ) (f : ℝ) (j : ℤ) (g : ℝ) (x0 : 0 ≤ x := by norm_num) (θ0 : 0 ≤ θ := by norm_num) (f0 : 0 ≤ f := by norm_num)
    (g0 : 0 ≤ g := by norm_num) (a : x ≤ 2 ^ i * poly f := by norm_num [poly]) (b : (i + f) * θ ≤ j - g := by norm_num)
    (w0 : 0 ≤ w := by norm_num) (c : 2 ^ j ≤ w * poly g := by norm_num [poly]) : x ^ θ ≤ w :=
  (Graupel.Sizes.power_le x0 (a.trans (under i f f0 rfl)) θ0 le_rfl).trans (above j g g0 b w0 c)
theorem whole (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ)) = 1 / 2 ^ k := by rw [rpow_neg zero_le_two, rpow_natCast, one_div]
theorem exp_small {x : ℝ} (x0 : 0 ≤ x) (l : x ≤ 0.0000999) : exp x ≤ 1.0001 := by
  have := exp_bound' (x := x) x0 (l.trans (by norm_num)) (n := 2) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at this
  nlinarith
theorem key_le (k : ℕ) {K : ℝ} (l : 2.3135 / 2 ^ k + 1 / 2 ^ 197 ≤ K) : 2 ^ (1.21 : ℝ) * 2 ^ (-(k : ℝ)) + 2 ^ (-197 : ℝ) ≤ K := by
  have a : (2 : ℝ) ^ (1.21 : ℝ) ≤ 2.3135 := by
    rw [show (1.21 : ℝ) = 1 + 0.21 by norm_num, rpow_add two_pos, rpow_one, rpow_def_of_pos two_pos]
    have := exp_le_exp.2 (show log 2 * 0.21 ≤ 0.14557 by linarith [log_two_lt_d9])
    have := exp_bound' (x := 0.14557) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [sum_range_succ, Nat.factorial] at this ⊢; linarith
  have b := whole 197
  rw [whole k, show (-197 : ℝ) = -((197 : ℕ) : ℝ) by norm_num, b, mul_one_div]
  exact le_trans (by gcongr) l

/-! ## The chain -/
theorem chain {T qH : ℕ} {p x K ν b r s w₁ w₂ w₃ w₄ y : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 2 ^ (-13 : ℝ)) (x0 : 0 ≤ x)
    (key : 2 ^ (1.21 : ℝ) * x + 2 ^ (-197 : ℝ) ≤ K) (most : (qH : ℝ) + 9 * (2 ^ 64 : ℕ) ≤ 2 ^ 256)
    (many : calls (qH + 9 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 256 ≤ ν)
    (hb : 1 / 2 ^ 158 + 1.0001 * ((1 / 2 ^ 13 + 1 / 2 ^ 20) * K + 1 / 2 ^ 135 + 1.0001 * w₁) ≤ b)
    (h₁ : (1.2125 * (K / T)) ^ (639 / 640 : ℝ) ≤ w₁) (hr : 1.0832 * w₂ + 1.3196 / 2 ^ 137 ≤ r)
    (h₂ : (1.0001 * (4 / 3) * b) ^ (449 / 450 : ℝ) ≤ w₂) (hs : ν + 1.0644 / 2 ^ 131 + w₃ ≤ s)
    (h₃ : (1.048 * (2 * ν + r)) ^ (4095 / 4096 : ℝ) ≤ w₃) (h₄ : (1.194 * (s + 1.625 / 2 ^ 134)) ^ (639 / 640 : ℝ) ≤ w₄)
    (last : 1.0001 * T * (1.4143 / 2 ^ 131 + 1.0001 * w₄) ≤ y) : size T qH (2 ^ 64) (2 ^ (-130.91 : ℝ)) p x ≤ y := by
  have e (k : ℕ) {z : ℝ} (h : z = -(k : ℝ)) : (2 : ℝ) ^ z = 1 / 2 ^ k := h ▸ whole k
  have tiny (k : ℕ) (l : 14 ≤ k) {z : ℝ} (h : z = -(k : ℝ)) : exp (2 ^ z) ≤ 1.0001 := exp_small (by positivity) (by
    rw [e k h]; exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two l)).trans (by norm_num))
  have c₁ : exp (640 * 2 ^ (-11.7 : ℝ)) ≤ 1.2125 := by
    have a : (2 : ℝ) ^ (-11.7 : ℝ) ≤ 0.0003009 := above (-11) 0.7 (by norm_num) (by norm_num) (by norm_num) (by norm_num [poly])
    refine (exp_le_exp.2 (show _ ≤ (0.1926 : ℝ) by linarith)).trans ?_
    have := exp_bound' (x := 0.1926) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [sum_range_succ, Nat.factorial] at this ⊢; linarith
  have c₂ : exp (640 * 2 ^ (-11.87 : ℝ)) ≤ 1.194 := by
    have a : (2 : ℝ) ^ (-11.87 : ℝ) ≤ 0.000268 := above (-11) 0.87 (by norm_num) (by norm_num) (by norm_num) (by norm_num [poly])
    refine (exp_le_exp.2 (show _ ≤ (0.1766 : ℝ) by linarith)).trans ?_
    have := exp_bound' (x := 0.1766) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [sum_range_succ, Nat.factorial] at this ⊢; linarith
  have c₃ : exp (2 ^ (-13.4 : ℝ)) ≤ 1.0001 := exp_small (by positivity)
    (above (-13) 0.4 (by norm_num) (by norm_num) (by norm_num) (by norm_num [poly]))
  have c₄ : (2 : ℝ) ^ (0.0001 : ℝ) ≤ 1.0001 := by
    rw [rpow_def_of_pos two_pos]
    exact exp_small (mul_nonneg (log_nonneg one_le_two) (by norm_num)) (by linarith [log_two_lt_d9])
  have c₅ : (2 : ℝ) ^ (0.1151 : ℝ) ≤ 1.0832 := by
    rw [rpow_def_of_pos two_pos]
    have := exp_le_exp.2 (show log 2 * 0.1151 ≤ 0.0798 by linarith [log_two_lt_d9])
    have := exp_bound' (x := 0.0798) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [sum_range_succ, Nat.factorial] at this ⊢; linarith
  have c₆ := Graupel.Sizes.least_le
  have c₇ := two_le (x := -130.91) (-131) 9 100 1.0644 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c₈ := two_le (x := -133.3) (-134) 7 10 1.625 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c₉ : (2 : ℝ) ^ (0.0001 : ℝ) / keyTestRate ≤ 1.0001 * (4 / 3) := by
    have k : 3 / 4 ≤ keyTestRate := Graupel.Sizes.rate
    rw [div_le_iff₀ (by linarith)]; linarith
  have n0 := Figure.calls_nonneg (qH + 9 * 2 ^ 64) (2 ^ 64 + 1)
  have ck := Figure.checks_le most
  have ck0 : 0 ≤ checks ((qH : ℝ) + 9 * (2 ^ 64 : ℕ)) := le_trans (by positivity) (Figure.checks_ge (by positivity))
  simp only [size]
  generalize calls (qH + 9 * 2 ^ 64) (2 ^ 64 + 1) = n at many n0 ⊢
  have k0 : 0 ≤ 2 ^ (1.21 : ℝ) * x + 2 ^ (-197 : ℝ) := by positivity
  generalize 2 ^ (1.21 : ℝ) * x + 2 ^ (-197 : ℝ) = k at key k0 ⊢
  have a0 : 0 ≤ (p + 2 ^ (-20 : ℝ)) * k := by positivity
  have b0 := (rises_back a0).nonneg (k / T) (by positivity)
  have b1 : back ((p + 2 ^ (-20 : ℝ)) * k) (k / T) ≤ b := by
    refine le_trans ?_ hb
    rw [e 13 (z := -13) (by norm_num)] at p1
    rw [back, e 158 (z := -158) (by norm_num), e 135 (z := -135) (by norm_num), e 20 (z := -20) (by norm_num)]
    refine add_le_add_right (mul_le_mul c₄ (add_le_add (add_le_add_left (by gcongr) _) (mul_le_mul (tiny 60 (z := -60) (by norm_num) (by norm_num))
      ((rpow_le_rpow (by positivity) (mul_le_mul c₁ (by gcongr) (by positivity) (by norm_num)) (by norm_num)).trans h₁) (by positivity) (by norm_num))) (by positivity) (by norm_num)) _
  generalize back ((p + 2 ^ (-20 : ℝ)) * k) (k / T) = v at b0 b1 ⊢
  have r0 := rises_rejection.nonneg v b0
  have r1 : rejection v ≤ r := le_trans (add_le_add (mul_le_mul c₅ ((rpow_le_rpow (mul_nonneg (div_nonneg (by positivity) ENNReal.toReal_nonneg) b0)
    (mul_le_mul c₉ b1 b0 (by norm_num)) (by norm_num)).trans h₂) (rpow_nonneg (mul_nonneg (div_nonneg (by positivity) ENNReal.toReal_nonneg) b0) _)
      (by norm_num)) (c₆.trans (by norm_num))) hr
  have s0 := (rises_bound n0 (show (0 : ℝ) ≤ 2 ^ (-130.91 : ℝ) by positivity) (show 0 ≤ 0 + n / 2 ^ 256 by positivity) le_rfl).nonneg v b0
  have s1 : bound n (2 ^ (-130.91 : ℝ)) (0 + n / 2 ^ 256) 0 v ≤ s := by
    refine le_trans (add_le_add (add_le_add ((zero_add _).trans_le many) (c₇.trans (by norm_num)))
      ((rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (add_le_add ?_ r1) (by norm_num)) (by norm_num)).trans h₃)) hs
    have : n / 2 ^ 255 = 2 * (n / 2 ^ 256) := by ring
    linarith
  generalize bound n (2 ^ (-130.91 : ℝ)) (0 + n / 2 ^ 256) 0 v = u at s0 s1 ⊢
  have last' : price u ≤ 1.0001 * w₄ := mul_le_mul c₃ ((rpow_le_rpow (by positivity)
    (mul_le_mul c₂ (add_le_add s1 (c₈.trans (by norm_num))) (by positivity) (by norm_num)) (by norm_num)).trans h₄) (by positivity) (by norm_num)
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (tiny 70 (z := -70) (by norm_num) (by norm_num)) T.cast_nonneg)
    (add_le_add (ck.trans (by norm_num)) last') (add_nonneg ck0 (rises_price.nonneg u s0)) (by positivity)) last

/-! ## The table -/
section
variable {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 2 ^ (-13 : ℝ))
include p0 p1
theorem few2 : size 2 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-128.1 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131)) p0 p1 (by positivity) (by norm_num)
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5024 / 2 ^ 198)) (-198) 0.2782 (-197) 0.4128) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824)
    (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458)
    (le_trans (by norm_num [poly]) (under (-129) 0.9 (by norm_num) (by norm_num)))
theorem few17 : size 17 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-125 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131)) p0 p1 (by positivity) (by norm_num)
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.4187 / 2 ^ 201)) (-201) 0.1907 (-200) 0.4955) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824)
    (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458)
    (le_trans (by norm_num [poly]) (under (-125) 0 (by norm_num) (by norm_num)))
theorem few67 : size 67 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-123 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131)) p0 p1 (by positivity) (by norm_num)
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.443 / 2 ^ 203)) (-203) 0.2121 (-202) 0.471) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824)
    (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458)
    (le_trans (by norm_num [poly]) (under (-123) 0 (by norm_num) (by norm_num)))
theorem few128 : size 128 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-122.1 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131)) p0 p1 (by positivity) (by norm_num)
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5122 / 2 ^ 204)) (-204) 0.2782 (-203) 0.4034) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824)
    (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458)
    (le_trans (by norm_num [poly]) (under (-123) 0.9 (by norm_num) (by norm_num)))
theorem many2 : size 2 (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-123.7 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126)) p0 p1 (by positivity) (by norm_num)
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5024 / 2 ^ 198)) (-198) 0.2782 (-197) 0.4128) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954)
    (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856)
    (le_trans (by norm_num [poly]) (under (-124) 0.3 (by norm_num) (by norm_num)))
theorem many17 : size 17 (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-120.6 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126)) p0 p1 (by positivity) (by norm_num)
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.4187 / 2 ^ 201)) (-201) 0.1907 (-200) 0.4955) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954)
    (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856)
    (le_trans (by norm_num [poly]) (under (-121) 0.4 (by norm_num) (by norm_num)))
theorem many67 : size 67 (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-118.6 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126)) p0 p1 (by positivity) (by norm_num)
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.443 / 2 ^ 203)) (-203) 0.2121 (-202) 0.471) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954)
    (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856)
    (le_trans (by norm_num [poly]) (under (-119) 0.4 (by norm_num) (by norm_num)))
theorem many128 : size 128 (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-117.7 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126)) p0 p1 (by positivity) (by norm_num)
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5122 / 2 ^ 204)) (-204) 0.2782 (-203) 0.4034) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954)
    (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856)
    (le_trans (by norm_num [poly]) (under (-118) 0.3 (by norm_num) (by norm_num)))
theorem near2 : size 2 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-124.7 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.619 / 2 ^ 128)) (r := (1.4231 / 2 ^ 127)) (s := (1.5905 / 2 ^ 127)) p0 p1 (by positivity) (key_le 128 (by norm_num))
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.6105 / 2 ^ 128)) (-128) 0.4882 (-127) 0.3125) (by norm_num)
    (step (w := (1.3126 / 2 ^ 127)) (-127) 0.1103 (-126) 0.6077) (by norm_num)
    (step (w := (1.5239 / 2 ^ 127)) (-127) 0.5768 (-126) 0.3923)
    (step (w := (1.0983 / 2 ^ 126)) (-127) 0.9376 (-125) 0.8654)
    (le_trans (by norm_num [poly]) (under (-125) 0.3 (by norm_num) (by norm_num)))
theorem near17 : size 17 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-123.9 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.5859 / 2 ^ 131)) (r := (1.4097 / 2 ^ 130)) (s := (1.0214 / 2 ^ 129)) p0 p1 (by positivity) (key_le 128 (by norm_num))
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5208 / 2 ^ 131)) (-131) 0.4007 (-130) 0.3952) (by norm_num)
    (step (w := (1.2919 / 2 ^ 130)) (-130) 0.0805 (-129) 0.6307) (by norm_num)
    (step (w := (1.5104 / 2 ^ 130)) (-130) 0.5632 (-129) 0.4051)
    (step (w := (1.4718 / 2 ^ 129)) (-129) 0.3564 (-128) 0.4425)
    (le_trans (by norm_num [poly]) (under (-124) 0.1 (by norm_num) (by norm_num)))
theorem near67 : size 67 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-122.7 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.8064 / 2 ^ 133)) (r := (1.6397 / 2 ^ 132)) (s := (1.9433 / 2 ^ 131)) p0 p1 (by positivity) (key_le 128 (by norm_num))
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5469 / 2 ^ 133)) (-133) 0.4221 (-132) 0.3707) (by norm_num)
    (step (w := (1.4756 / 2 ^ 132)) (-132) 0.2684 (-131) 0.4388) (by norm_num)
    (step (w := (1.7576 / 2 ^ 132)) (-132) 0.7815 (-131) 0.1864)
    (step (w := (1.4748 / 2 ^ 130)) (-130) 0.3578 (-129) 0.4396)
    (le_trans (by norm_num [poly]) (under (-123) 0.3 (by norm_num) (by norm_num)))
theorem near128 : size 128 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-121.9 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.0699 / 2 ^ 133)) (r := (1.9781 / 2 ^ 133)) (s := (1.5948 / 2 ^ 131)) p0 p1 (by positivity) (key_le 128 (by norm_num))
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.6211 / 2 ^ 134)) (-134) 0.4882 (-133) 0.3031) (by norm_num)
    (step (w := (1.75 / 2 ^ 133)) (-133) 0.5128 (-132) 0.1927) (by norm_num)
    (step (w := (1.0606 / 2 ^ 132)) (-132) 0.0518 (-131) 0.9159)
    (step (w := (1.2358 / 2 ^ 130)) (-130) 0.1022 (-129) 0.6948)
    (le_trans (by norm_num [poly]) (under (-122) 0.1 (by norm_num) (by norm_num)))
theorem far2 : size 2 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-106.9 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.5802 / 2 ^ 110)) (r := (1.35 / 2 ^ 109)) (s := (1.4413 / 2 ^ 109)) p0 p1 (by positivity) (key_le 110 (by norm_num))
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5795 / 2 ^ 110)) (-110) 0.4882 (-109) 0.3406) (by norm_num)
    (step (w := (1.2463 / 2 ^ 109)) (-109) 0.0753 (-108) 0.6826) (by norm_num)
    (step (w := (1.4412 / 2 ^ 109)) (-109) 0.5007 (-108) 0.4728)
    (step (w := (1.9355 / 2 ^ 109)) (-109) 0.7836 (-108) 0.0473)
    (le_trans (by norm_num [poly]) (under (-107) 0.1 (by norm_num) (by norm_num)))
theorem far17 : size 17 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-106.9 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.4941 / 2 ^ 113)) (r := (1.2836 / 2 ^ 112)) (s := (1.3712 / 2 ^ 112)) p0 p1 (by positivity) (key_le 110 (by norm_num))
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.4915 / 2 ^ 113)) (-113) 0.4007 (-112) 0.4233) (by norm_num)
    (step (w := (1.185 / 2 ^ 112)) (-113) 0.9956 (-111) 0.7555) (by norm_num)
    (step (w := (1.3711 / 2 ^ 112)) (-112) 0.4279 (-111) 0.5448)
    (step (w := (1.8473 / 2 ^ 112)) (-112) 0.7115 (-111) 0.1146)
    (le_trans (by norm_num [poly]) (under (-107) 0.1 (by norm_num) (by norm_num)))
theorem far67 : size 67 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-106.9 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.5265 / 2 ^ 115)) (r := (1.3144 / 2 ^ 114)) (s := (1.4045 / 2 ^ 114)) p0 p1 (by positivity) (key_le 110 (by norm_num))
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.517 / 2 ^ 115)) (-115) 0.4221 (-114) 0.3988) (by norm_num)
    (step (w := (1.2134 / 2 ^ 114)) (-114) 0.0255 (-113) 0.7212) (by norm_num)
    (step (w := (1.4044 / 2 ^ 114)) (-114) 0.4621 (-113) 0.5101)
    (step (w := (1.8964 / 2 ^ 114)) (-114) 0.7462 (-113) 0.0768)
    (le_trans (by norm_num [poly]) (under (-107) 0.1 (by norm_num) (by norm_num)))
theorem far128 : size 128 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-106.9 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.6083 / 2 ^ 116)) (r := (1.3868 / 2 ^ 115)) (s := (1.4821 / 2 ^ 115)) p0 p1 (by positivity) (key_le 110 (by norm_num))
    (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5897 / 2 ^ 116)) (-116) 0.4882 (-115) 0.3313) (by norm_num)
    (step (w := (1.2802 / 2 ^ 115)) (-115) 0.1008 (-114) 0.6438) (by norm_num)
    (step (w := (1.482 / 2 ^ 115)) (-115) 0.5395 (-114) 0.4325)
    (step (w := (1.0025 / 2 ^ 114)) (-115) 0.824 (-113) 0.9975)
    (le_trans (by norm_num [poly]) (under (-107) 0.1 (by norm_num) (by norm_num)))
end
theorem floor : AtZero := fun p p0 p1 => by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨⟨few2 p0 p1, many2 p0 p1⟩, ⟨few17 p0 p1, many17 p0 p1⟩, ⟨few67 p0 p1, many67 p0 p1⟩, few128 p0 p1, many128 p0 p1⟩
theorem gains : Gains := fun p p0 p1 => by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨⟨near2 p0 p1, far2 p0 p1⟩, ⟨near17 p0 p1, far17 p0 p1⟩, ⟨near67 p0 p1, far67 p0 p1⟩, near128 p0 p1, far128 p0 p1⟩
/-- Each step of the bound keeps a value of at most 1 or raises it. -/
theorem keeps {k a c θ y : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1) (a1 : 1 ≤ a) (c1 : 1 ≤ c) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (l : k ≤ y) :
    k ≤ a * (c * y) ^ θ :=
  le_trans ((self_le_rpow_of_le_one k0 k1 θ1).trans (rpow_le_rpow k0 (l.trans (le_mul_of_one_le_left (k0.trans l) c1)) θ0))
    (le_mul_of_one_le_left (rpow_nonneg (mul_nonneg (zero_le_one.trans c1) (k0.trans l)) _) a1)
theorem before_le : Before := fun T qH M ε x ε0 x0 x1 => by
  have a : (2 : ℝ) ^ (1.21 : ℝ) ≤ 4 := (rpow_le_rpow_of_exponent_le one_le_two (show (1.21 : ℝ) ≤ 2 by norm_num)).trans (by norm_num)
  have k0 : 0 ≤ 2 ^ (1.21 : ℝ) * x := by positivity
  have k1 : 2 ^ (1.21 : ℝ) * x ≤ 1 := (mul_le_mul a x1 x0 (by norm_num)).trans (by norm_num)
  have n0 := Figure.calls_nonneg (qH + 9 * M) (M + 1)
  have rate : 1 ≤ (2 : ℝ) ^ (0.0001 : ℝ) / keyTestRate := by
    have k : 3 / 4 ≤ keyTestRate := Graupel.Sizes.rate
    have k' : keyTestRate ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ (mean_ind ..).symm.trans_le (mean_ind_le_one ..))
    exact (one_le_div (by linarith)).2 (k'.trans (one_le_rpow one_le_two (by norm_num)))
  simp only [guessed]
  generalize calls (qH + 9 * M) (M + 1) = n at n0 ⊢
  generalize 2 ^ (1.21 : ℝ) * x = k at k0 k1 ⊢
  have r : k ≤ rejection k := le_add_of_le_of_nonneg (keeps k0 k1 (one_le_rpow one_le_two (by norm_num)) rate (by norm_num) (by norm_num) le_rfl)
    (by positivity)
  have s : k ≤ bound n ε (0 + n / 2 ^ 256) 0 k := le_add_of_nonneg_of_le (by positivity) ((keeps k0 k1 le_rfl (by norm_num) (by norm_num)
    (by norm_num) (le_add_of_nonneg_of_le (by positivity) r)).trans_eq (one_mul _))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (le_trans (by positivity) (Figure.checks_ge (by positivity)))
    (keeps k0 k1 (one_le_exp (by positivity)) (one_le_exp (by positivity)) (by norm_num) (by norm_num)
      (le_add_of_le_of_nonneg s (by positivity)))) T.cast_nonneg
end Size
theorem figures : Figures := ⟨Size.floor, Size.gains, Size.before_le⟩
end Graupel.Adaptive.Keygen.Back
