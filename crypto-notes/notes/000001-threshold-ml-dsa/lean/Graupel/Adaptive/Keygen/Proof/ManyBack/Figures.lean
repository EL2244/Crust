import Graupel.Adaptive.Keygen.Statement.ManyBackCosts
import Graupel.Adaptive.Keygen.Proof.NetBack.Figures
/-! # Part (b) for many key generations: the figures of the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Size.Sessions
open Real Finset Common Graupel.Proof.Two.Flood
open Moulin.Engine (soundnessError)
open Graupel.Keygen.Whole (checks price)

set_option exponentiation.threshold 300 in
/-- The size for n starts, from the size for one start. -/
theorem times {T n qH M : ℕ} {ε p x y : ℝ} (most : T ≤ 128) (few : n ≤ 2 ^ 40) (y0 : 0 ≤ y)
    (l : 1.0001 * NetBack.size T (qH + 16391 * M) M ε p x ≤ y) : ManyBack.size T n qH M ε p x ≤ n * y := by
  rcases n.eq_zero_or_pos with rfl | pos
  · simp [ManyBack.size]
  have n0 : (0 : ℝ) < n := by exact_mod_cast pos
  have n1 : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast few
  have T1 : (T : ℝ) ≤ 128 := by exact_mod_cast most
  have c₁ : exp (T * n * 2 ^ (-75.79 : ℝ)) ≤ 1.0001 := exp_small (by positivity) (by
    have a : (2 : ℝ) ^ (-75.79 : ℝ) ≤ 1 / 2 ^ 75 :=
      (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq ((show (-75 : ℝ) = -(75 : ℕ) by norm_num) ▸ whole 75)
    exact (mul_le_mul (mul_le_mul T1 n1 n0.le (by norm_num)) a (by positivity) (by norm_num)).trans (by norm_num))
  simp only [NetBack.size, ManyBack.size] at l ⊢
  rw [show qH + 16391 * M + 9 * M = qH + 16400 * M by ring, show ((qH + 16391 * M : ℕ) : ℝ) + 9 * M = (qH + 16400 * M : ℕ) by push_cast; ring,
    one_mul, one_add_one_eq_two] at l
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm (T : ℝ) n, mul_div_mul_left _ _ n0.ne', mul_comm (n : ℝ) T]
  generalize (T / 2 ^ 294 + soundnessError 1 + _ : ℝ) = z at l ⊢
  rcases le_total z 0 with z0 | z0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) z0).trans (by positivity)
  have e : exp (T * n * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ)) ≤ 1.0001 * exp (T * 1 * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ)) := by
    rw [exp_add]
    exact mul_le_mul c₁ (exp_le_exp.2 (le_add_of_nonneg_left (by positivity))) (exp_pos _).le (by norm_num)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (by positivity)) z0).trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left l n0.le))
variable {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 2 ^ (-13 : ℝ))
include p0 p1
theorem few2 : 1.0001 * NetBack.size 2 (2 ^ 84 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-127.7 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1 / 2 ^ 190)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131))
    p0 p1 (by positivity) Size.Lattice.key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 189)) (-190) 0 (-189) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824) (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-128) 0.3 (by norm_num) (by norm_num)))
theorem few17 : 1.0001 * NetBack.size 17 (2 ^ 84 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-124.6 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1 / 2 ^ 190)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131))
    p0 p1 (by positivity) Size.Lattice.key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 189)) (-190) 0 (-189) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824) (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-125) 0.4 (by norm_num) (by norm_num)))
theorem few67 : 1.0001 * NetBack.size 67 (2 ^ 84 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-122.7 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1 / 2 ^ 190)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131))
    p0 p1 (by positivity) Size.Lattice.key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 189)) (-190) 0 (-189) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824) (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-123) 0.3 (by norm_num) (by norm_num)))
theorem few128 : 1.0001 * NetBack.size 128 (2 ^ 84 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-121.7 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1 / 2 ^ 190)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131))
    p0 p1 (by positivity) Size.Lattice.key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 189)) (-190) 0 (-189) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824) (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-122) 0.3 (by norm_num) (by norm_num)))
theorem many2 : 1.0001 * NetBack.size 2 (2 ^ 128 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-123.7 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1 / 2 ^ 190)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126))
    p0 p1 (by positivity) Size.Lattice.key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 189)) (-190) 0 (-189) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954) (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-124) 0.3 (by norm_num) (by norm_num)))
theorem many17 : 1.0001 * NetBack.size 17 (2 ^ 128 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-120.7 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1 / 2 ^ 190)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126))
    p0 p1 (by positivity) Size.Lattice.key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 189)) (-190) 0 (-189) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954) (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-121) 0.3 (by norm_num) (by norm_num)))
theorem many67 : 1.0001 * NetBack.size 67 (2 ^ 128 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-118.7 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1 / 2 ^ 190)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126))
    p0 p1 (by positivity) Size.Lattice.key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 189)) (-190) 0 (-189) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954) (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-119) 0.3 (by norm_num) (by norm_num)))
theorem many128 : 1.0001 * NetBack.size 128 (2 ^ 128 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p 0 ≤ 2 ^ (-117.7 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1 / 2 ^ 190)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126))
    p0 p1 (by positivity) Size.Lattice.key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 189)) (-190) 0 (-189) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954) (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-118) 0.3 (by norm_num) (by norm_num)))
theorem near2 : 1.0001 * NetBack.size 2 (2 ^ 84 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-124.7 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.619 / 2 ^ 128)) (r := (1.4231 / 2 ^ 127)) (s := (1.5905 / 2 ^ 127))
    p0 p1 (by positivity) (Size.Lattice.key_more 128 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.6105 / 2 ^ 128)) (-128) 0.4882 (-127) 0.3125) (by norm_num)
    (step (w := (1.3126 / 2 ^ 127)) (-127) 0.1103 (-126) 0.6077) (by norm_num)
    (step (w := (1.5239 / 2 ^ 127)) (-127) 0.5768 (-126) 0.3923) (step (w := (1.0983 / 2 ^ 126)) (-127) 0.9376 (-125) 0.8654) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-125) 0.3 (by norm_num) (by norm_num)))
theorem near17 : 1.0001 * NetBack.size 17 (2 ^ 84 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-123.8 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.5859 / 2 ^ 131)) (r := (1.4097 / 2 ^ 130)) (s := (1.0214 / 2 ^ 129))
    p0 p1 (by positivity) (Size.Lattice.key_more 128 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.5208 / 2 ^ 131)) (-131) 0.4007 (-130) 0.3952) (by norm_num)
    (step (w := (1.2919 / 2 ^ 130)) (-130) 0.0805 (-129) 0.6307) (by norm_num)
    (step (w := (1.5104 / 2 ^ 130)) (-130) 0.5632 (-129) 0.4051) (step (w := (1.4718 / 2 ^ 129)) (-129) 0.3564 (-128) 0.4425) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-124) 0.2 (by norm_num) (by norm_num)))
theorem near67 : 1.0001 * NetBack.size 67 (2 ^ 84 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-122.4 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.8064 / 2 ^ 133)) (r := (1.6397 / 2 ^ 132)) (s := (1.9433 / 2 ^ 131))
    p0 p1 (by positivity) (Size.Lattice.key_more 128 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.5469 / 2 ^ 133)) (-133) 0.4221 (-132) 0.3707) (by norm_num)
    (step (w := (1.4756 / 2 ^ 132)) (-132) 0.2684 (-131) 0.4388) (by norm_num)
    (step (w := (1.7576 / 2 ^ 132)) (-132) 0.7815 (-131) 0.1864) (step (w := (1.4748 / 2 ^ 130)) (-130) 0.3578 (-129) 0.4396) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-123) 0.6 (by norm_num) (by norm_num)))
theorem near128 : 1.0001 * NetBack.size 128 (2 ^ 84 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-121.6 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.0699 / 2 ^ 133)) (r := (1.9781 / 2 ^ 133)) (s := (1.5948 / 2 ^ 131))
    p0 p1 (by positivity) (Size.Lattice.key_more 128 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.6211 / 2 ^ 134)) (-134) 0.4882 (-133) 0.3031) (by norm_num)
    (step (w := (1.75 / 2 ^ 133)) (-133) 0.5128 (-132) 0.1927) (by norm_num)
    (step (w := (1.0606 / 2 ^ 132)) (-132) 0.0518 (-131) 0.9159) (step (w := (1.2358 / 2 ^ 130)) (-130) 0.1022 (-129) 0.6948) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-122) 0.4 (by norm_num) (by norm_num)))
theorem far2 : 1.0001 * NetBack.size 2 (2 ^ 84 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-106.9 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.5802 / 2 ^ 110)) (r := (1.35 / 2 ^ 109)) (s := (1.4413 / 2 ^ 109))
    p0 p1 (by positivity) (Size.Lattice.key_more 110 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.5795 / 2 ^ 110)) (-110) 0.4882 (-109) 0.3406) (by norm_num)
    (step (w := (1.2463 / 2 ^ 109)) (-109) 0.0753 (-108) 0.6826) (by norm_num)
    (step (w := (1.4412 / 2 ^ 109)) (-109) 0.5007 (-108) 0.4728) (step (w := (1.9355 / 2 ^ 109)) (-109) 0.7836 (-108) 0.0473) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-107) 0.1 (by norm_num) (by norm_num)))
theorem far17 : 1.0001 * NetBack.size 17 (2 ^ 84 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-106.9 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.4941 / 2 ^ 113)) (r := (1.2836 / 2 ^ 112)) (s := (1.3712 / 2 ^ 112))
    p0 p1 (by positivity) (Size.Lattice.key_more 110 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.4915 / 2 ^ 113)) (-113) 0.4007 (-112) 0.4233) (by norm_num)
    (step (w := (1.185 / 2 ^ 112)) (-113) 0.9956 (-111) 0.7555) (by norm_num)
    (step (w := (1.3711 / 2 ^ 112)) (-112) 0.4279 (-111) 0.5448) (step (w := (1.8473 / 2 ^ 112)) (-112) 0.7115 (-111) 0.1146) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-107) 0.1 (by norm_num) (by norm_num)))
theorem far67 : 1.0001 * NetBack.size 67 (2 ^ 84 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-106.9 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.5265 / 2 ^ 115)) (r := (1.3144 / 2 ^ 114)) (s := (1.4045 / 2 ^ 114))
    p0 p1 (by positivity) (Size.Lattice.key_more 110 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.517 / 2 ^ 115)) (-115) 0.4221 (-114) 0.3988) (by norm_num)
    (step (w := (1.2134 / 2 ^ 114)) (-114) 0.0255 (-113) 0.7212) (by norm_num)
    (step (w := (1.4044 / 2 ^ 114)) (-114) 0.4621 (-113) 0.5101) (step (w := (1.8964 / 2 ^ 114)) (-114) 0.7462 (-113) 0.0768) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-107) 0.1 (by norm_num) (by norm_num)))
theorem far128 : 1.0001 * NetBack.size 128 (2 ^ 84 + 16391 * 2 ^ 64) (2 ^ 64) (2 ^ (-130.91 : ℝ)) p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-106.9 : ℝ) :=
  (mul_le_mul_of_nonneg_left (Size.Lattice.lift (by norm_num) (by norm_num) p0 (by positivity) (chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.6083 / 2 ^ 116)) (r := (1.3868 / 2 ^ 115)) (s := (1.4821 / 2 ^ 115))
    p0 p1 (by positivity) (Size.Lattice.key_more 110 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.5897 / 2 ^ 116)) (-116) 0.4882 (-115) 0.3313) (by norm_num)
    (step (w := (1.2802 / 2 ^ 115)) (-115) 0.1008 (-114) 0.6438) (by norm_num)
    (step (w := (1.482 / 2 ^ 115)) (-115) 0.5395 (-114) 0.4325) (step (w := (1.0025 / 2 ^ 114)) (-115) 0.824 (-113) 0.9975) le_rfl)) (by norm_num)).trans
    (le_trans (by norm_num [poly]) (under (-107) 0.1 (by norm_num) (by norm_num)))
omit p0 p1 in
theorem _root_.Graupel.Adaptive.Keygen.ManyBack.figures : ManyBack.Figures := fun p p0 p1 n few => by
  have t {T qH : ℕ} {x y : ℝ} (most : T ≤ 128) := times (T := T) (qH := qH) (M := 2 ^ 64) (ε := 2 ^ (-130.91 : ℝ)) (p := p) (x := x)
    (y := 2 ^ y) most few (by positivity)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨⟨t (by norm_num) (few2 p0 p1), t (by norm_num) (many2 p0 p1), t (by norm_num) (near2 p0 p1), t (by norm_num) (far2 p0 p1)⟩,
    ⟨t (by norm_num) (few17 p0 p1), t (by norm_num) (many17 p0 p1), t (by norm_num) (near17 p0 p1), t (by norm_num) (far17 p0 p1)⟩,
    ⟨t (by norm_num) (few67 p0 p1), t (by norm_num) (many67 p0 p1), t (by norm_num) (near67 p0 p1), t (by norm_num) (far67 p0 p1)⟩,
    t (by norm_num) (few128 p0 p1), t (by norm_num) (many128 p0 p1), t (by norm_num) (near128 p0 p1), t (by norm_num) (far128 p0 p1)⟩
end Graupel.Adaptive.Keygen.Back.Size.Sessions
