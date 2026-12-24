import Graupel.Adaptive.Keygen.Statement.Rare
import Graupel.Adaptive.Keygen.Proof.Back.Figures
import Graupel.Adaptive.Keygen.Proof.Back.RareParts
import Graupel.Keygen.Whole.Witness.BitsRate
/-! # The rate of the norm bit, and the figures at this rate -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Real Finset Common Graupel.Proof.Two.Flood
open Graupel.Keygen.Whole (checks price)
theorem rare : Rare := by
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (le_trans (mean_mono _ fun v _ => ?_) Keygen.Whole.BitRate.Tail.norm_rare)
  split_ifs with h
  · exact zero_le
  · refine (ind_pos (not_le.1 fun l => h (Keygen.Whole.BitRate.bit_eq_one ?_ ?_))).ge
    · rw [Keygen.Whole.Products.tested_zero]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    · rw [Keygen.Whole.Products.tested_zero]; exact l
namespace Size.Proved
/-- The chain of Figures, at the proved rate. -/
theorem chain {T qH : ℕ} {p x K ν b r s w₁ w₂ w₃ w₄ y : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1 / 39) (x0 : 0 ≤ x)
    (key : 2 ^ (1.21 : ℝ) * x + 2 ^ (-197 : ℝ) ≤ K) (most : (qH : ℝ) + 9 * (2 ^ 64 : ℕ) ≤ 2 ^ 256)
    (many : calls (qH + 9 * 2 ^ 64) (2 ^ 64 + 1) / 2 ^ 256 ≤ ν)
    (hb : 1 / 2 ^ 158 + 1.0001 * ((1 / 39 + 1 / 2 ^ 20) * K + 1 / 2 ^ 135 + 1.0001 * w₁) ≤ b)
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

variable {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1 / 39)
include p0 p1
theorem few2 : size 2 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-128.2 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131)) p0 p1 (by positivity)
    (by norm_num) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5024 / 2 ^ 198)) (-198) 0.2782 (-197) 0.4128) (by norm_num) (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824) (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458)
    (le_trans (by norm_num [poly]) (under (-129) 0.8 (by norm_num) (by norm_num)))
theorem many2 : size 2 (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-123.8 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126)) p0 p1 (by positivity)
    (by norm_num) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5024 / 2 ^ 198)) (-198) 0.2782 (-197) 0.4128) (by norm_num) (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954) (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856)
    (le_trans (by norm_num [poly]) (under (-124) 0.2 (by norm_num) (by norm_num)))
theorem near2 : size 2 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-124.7 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.678 / 2 ^ 128)) (r := (1.4749 / 2 ^ 127)) (s := (1.646 / 2 ^ 127)) p0 p1 (by positivity)
    (key_le 128 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.6105 / 2 ^ 128)) (-128) 0.4882 (-127) 0.3125) (by norm_num) (step (w := (1.3604 / 2 ^ 127)) (-127) 0.162 (-126) 0.5561) (by norm_num)
    (step (w := (1.5794 / 2 ^ 127)) (-127) 0.6284 (-126) 0.3407) (step (w := (1.1363 / 2 ^ 126)) (-127) 0.9869 (-125) 0.8162)
    (le_trans (by norm_num [poly]) (under (-125) 0.3 (by norm_num) (by norm_num)))
theorem far2 : size 2 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-106.9 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.6392 / 2 ^ 110)) (r := (1.4003 / 2 ^ 109)) (s := (1.495 / 2 ^ 109)) p0 p1 (by positivity)
    (key_le 110 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5795 / 2 ^ 110)) (-110) 0.4882 (-109) 0.3406) (by norm_num) (step (w := (1.2927 / 2 ^ 109)) (-109) 0.1282 (-108) 0.6298) (by norm_num)
    (step (w := (1.4949 / 2 ^ 109)) (-109) 0.5535 (-108) 0.42) (step (w := (1.0047 / 2 ^ 108)) (-109) 0.8365 (-107) 0.9944)
    (le_trans (by norm_num [poly]) (under (-107) 0.1 (by norm_num) (by norm_num)))
theorem few17 : size 17 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-125.1 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131)) p0 p1 (by positivity)
    (by norm_num) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.4187 / 2 ^ 201)) (-201) 0.1907 (-200) 0.4955) (by norm_num) (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824) (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458)
    (le_trans (by norm_num [poly]) (under (-126) 0.9 (by norm_num) (by norm_num)))
theorem many17 : size 17 (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-120.7 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126)) p0 p1 (by positivity)
    (by norm_num) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.4187 / 2 ^ 201)) (-201) 0.1907 (-200) 0.4955) (by norm_num) (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954) (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856)
    (le_trans (by norm_num [poly]) (under (-121) 0.3 (by norm_num) (by norm_num)))
theorem near17 : size 17 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-123.8 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.0292 / 2 ^ 130)) (r := (1.8255 / 2 ^ 130)) (s := (1.2445 / 2 ^ 129)) p0 p1 (by positivity)
    (key_le 128 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5208 / 2 ^ 131)) (-131) 0.4007 (-130) 0.3952) (by norm_num) (step (w := (1.6757 / 2 ^ 130)) (-130) 0.4568 (-129) 0.2553) (by norm_num)
    (step (w := (1.9567 / 2 ^ 130)) (-130) 0.9368 (-129) 0.0316) (step (w := (1.7776 / 2 ^ 129)) (-129) 0.6293 (-128) 0.1701)
    (le_trans (by norm_num [poly]) (under (-124) 0.2 (by norm_num) (by norm_num)))
theorem far17 : size 17 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-106.6 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.9665 / 2 ^ 113)) (r := (1.6869 / 2 ^ 112)) (s := (1.8023 / 2 ^ 112)) p0 p1 (by positivity)
    (key_le 110 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.4915 / 2 ^ 113)) (-113) 0.4007 (-112) 0.4233) (by norm_num) (step (w := (1.5573 / 2 ^ 112)) (-112) 0.3909 (-111) 0.361) (by norm_num)
    (step (w := (1.8022 / 2 ^ 112)) (-112) 0.8225 (-111) 0.1503) (step (w := (1.2136 / 2 ^ 111)) (-111) 0.1057 (-110) 0.721)
    (le_trans (by norm_num [poly]) (under (-107) 0.4 (by norm_num) (by norm_num)))
theorem few67 : size 67 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-123.1 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131)) p0 p1 (by positivity)
    (by norm_num) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.443 / 2 ^ 203)) (-203) 0.2121 (-202) 0.471) (by norm_num) (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824) (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458)
    (le_trans (by norm_num [poly]) (under (-124) 0.9 (by norm_num) (by norm_num)))
theorem many67 : size 67 (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-118.7 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126)) p0 p1 (by positivity)
    (by norm_num) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.443 / 2 ^ 203)) (-203) 0.2121 (-202) 0.471) (by norm_num) (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954) (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856)
    (le_trans (by norm_num [poly]) (under (-119) 0.3 (by norm_num) (by norm_num)))
theorem near67 : size 67 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-122.4 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.848 / 2 ^ 132)) (r := (1.6532 / 2 ^ 131)) (s := (1.4181 / 2 ^ 130)) p0 p1 (by positivity)
    (key_le 128 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5469 / 2 ^ 133)) (-133) 0.4221 (-132) 0.3707) (by norm_num) (step (w := (1.5071 / 2 ^ 131)) (-131) 0.3012 (-130) 0.4083) (by norm_num)
    (step (w := (1.7717 / 2 ^ 131)) (-131) 0.7933 (-130) 0.1749) (step (w := (1.0446 / 2 ^ 129)) (-130) 0.8602 (-128) 0.938)
    (le_trans (by norm_num [poly]) (under (-123) 0.6 (by norm_num) (by norm_num)))
theorem far67 : size 67 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-105.8 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.708 / 2 ^ 114)) (r := (1.4678 / 2 ^ 113)) (s := (1.5682 / 2 ^ 113)) p0 p1 (by positivity)
    (key_le 110 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.517 / 2 ^ 115)) (-115) 0.4221 (-114) 0.3988) (by norm_num) (step (w := (1.355 / 2 ^ 113)) (-113) 0.1875 (-112) 0.5618) (by norm_num)
    (step (w := (1.5681 / 2 ^ 113)) (-113) 0.6215 (-112) 0.351) (step (w := (1.0583 / 2 ^ 112)) (-113) 0.9057 (-111) 0.9191)
    (le_trans (by norm_num [poly]) (under (-106) 0.2 (by norm_num) (by norm_num)))
theorem few128 : size 128 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-122.2 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131)) p0 p1 (by positivity)
    (by norm_num) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5122 / 2 ^ 204)) (-204) 0.2782 (-203) 0.4034) (by norm_num) (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824) (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458)
    (le_trans (by norm_num [poly]) (under (-123) 0.8 (by norm_num) (by norm_num)))
theorem many128 : size 128 (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-117.8 : ℝ) :=
  chain (K := (1.0001 / 2 ^ 197)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126)) p0 p1 (by positivity)
    (by norm_num) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5122 / 2 ^ 204)) (-204) 0.2782 (-203) 0.4034) (by norm_num) (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954) (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856)
    (le_trans (by norm_num [poly]) (under (-118) 0.2 (by norm_num) (by norm_num)))
theorem near128 : size 128 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-121.6 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.4797 / 2 ^ 132)) (r := (1.3295 / 2 ^ 131)) (s := (1.2446 / 2 ^ 130)) p0 p1 (by positivity)
    (key_le 128 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.6211 / 2 ^ 134)) (-134) 0.4882 (-133) 0.3031) (by norm_num) (step (w := (1.2083 / 2 ^ 131)) (-132) 0.9815 (-130) 0.7273) (by norm_num)
    (step (w := (1.4246 / 2 ^ 131)) (-131) 0.4786 (-130) 0.4895) (step (w := (1.8494 / 2 ^ 130)) (-130) 0.6849 (-129) 0.113)
    (le_trans (by norm_num [poly]) (under (-122) 0.4 (by norm_num) (by norm_num)))
theorem far128 : size 128 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-105.2 : ℝ) :=
  chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.3469 / 2 ^ 114)) (r := (1.1591 / 2 ^ 113)) (s := (1.2386 / 2 ^ 113)) p0 p1 (by positivity)
    (key_le 110 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num)
    (step (w := (1.5897 / 2 ^ 116)) (-116) 0.4882 (-115) 0.3313) (by norm_num) (step (w := (1.07 / 2 ^ 113)) (-114) 0.8454 (-112) 0.9031) (by norm_num)
    (step (w := (1.2385 / 2 ^ 113)) (-113) 0.2807 (-112) 0.6917) (step (w := (1.6706 / 2 ^ 113)) (-113) 0.5646 (-112) 0.2597)
    (le_trans (by norm_num [poly]) (under (-106) 0.8 (by norm_num) (by norm_num)))
end Size.Proved
open Size.Proved in
theorem atRare : AtRare := fun p p0 p1 => by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨⟨few2 p0 p1, many2 p0 p1, near2 p0 p1, far2 p0 p1⟩, ⟨few17 p0 p1, many17 p0 p1, near17 p0 p1, far17 p0 p1⟩,
    ⟨few67 p0 p1, many67 p0 p1, near67 p0 p1, far67 p0 p1⟩, few128 p0 p1, many128 p0 p1, near128 p0 p1, far128 p0 p1⟩
end Graupel.Adaptive.Keygen.Back
