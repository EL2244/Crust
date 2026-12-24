import Graupel.Adaptive.Keygen.Statement.RoundsBackCosts
import Graupel.Adaptive.Keygen.Proof.Back.Figures
import Graupel.Adaptive.Keygen.Proof.Net.Figures
/-! # Part (b) on real messages: the figures of the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Size.Messages
open Real Finset Common Graupel.Proof.Two.Flood
open Moulin.Engine (soundnessError)
open Graupel.Keygen.Whole (checks price)

theorem two_le_key : (2 : ℝ) ≤ 2 ^ (1.21 : ℝ) := (rpow_one 2).ge.trans (rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
theorem key_zero : 2 ^ (1.21 : ℝ) * (0 + 2 ^ (-176 : ℝ)) + 2 ^ (-197 : ℝ) ≤ (1 / 2 ^ 174 : ℝ) := by
  rw [zero_add]; exact key_le 176 (by norm_num)
theorem key_more (k : ℕ) {K : ℝ} (l : 2.3135 / 2 ^ k + 1 / 2 ^ 197 + 1 / 2 ^ 174 ≤ K) :
    2 ^ (1.21 : ℝ) * (2 ^ (-(k : ℝ)) + 2 ^ (-176 : ℝ)) + 2 ^ (-197 : ℝ) ≤ K := by
  have a := key_le k le_rfl
  have b := key_zero
  have : (0 : ℝ) ≤ 2 ^ (-197 : ℝ) := by positivity
  rw [zero_add] at b
  linarith [mul_add ((2 : ℝ) ^ (1.21 : ℝ)) (2 ^ (-(k : ℝ))) (2 ^ (-176 : ℝ))]
set_option exponentiation.threshold 300 in
/-- The size, from the size over the ideal engine at a slightly larger chance. -/
theorem lift {T qH q M : ℕ} {g p x y : ℝ} (same : q + 9 * M = qH + 6 * M) (pos : 1 ≤ T) (most : T ≤ 128) (g0 : 0 ≤ g) (g1 : g ≤ 1 / 2 ^ 184)
    (p0 : 0 ≤ p) (x0 : 0 ≤ x) (l : Back.size T q M (2 ^ (-130.91 : ℝ)) p (x + 2 ^ (-176 : ℝ)) ≤ y) :
    RoundsBack.size T qH M (2 ^ (-130.91 : ℝ)) g p x ≤ 1.0001 * T * (1.2313 / 2 ^ 131 + 1.001 / 2 ^ 135) + 1.0012 * y := by
  have e (k : ℕ) {z : ℝ} (h : z = -(k : ℝ)) : (2 : ℝ) ^ z = 1 / 2 ^ k := h ▸ whole k
  have T0 : (0 : ℝ) < T := by exact_mod_cast pos
  have T1 : (T : ℝ) ≤ 128 := by exact_mod_cast most
  have c₁ : exp (T * 2 ^ (-75.79 : ℝ) + 2 ^ (-70 : ℝ)) ≤ 1.0001 := exp_small (by positivity) (by
    have a : (2 : ℝ) ^ (-75.79 : ℝ) ≤ 1 / 2 ^ 75 :=
      (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (e 75 (z := -75) (by norm_num))
    have := mul_le_mul T1 a (by positivity) (by norm_num)
    rw [e 70 (z := -70) (by norm_num)]
    exact (add_le_add_left this _).trans (by norm_num))
  have c₂ := Net.factor_le (n := 1) (by norm_num)
  have c₃ : 4 * g + T / 2 ^ 294 + soundnessError 1 ≤ (1.2313 / 2 ^ 131 : ℝ) := by
    have a := two_le (x := -130.7) (-131) 3 10 1.2312 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have b : (T : ℝ) / 2 ^ 294 ≤ 128 / 2 ^ 294 := by gcongr
    unfold soundnessError
    rw [Nat.cast_one, one_mul]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left g1 (by norm_num)) b) (add_le_add Net.tiny a)).trans (by norm_num)
  have real : (q : ℝ) + 9 * M = qH + 6 * M := by exact_mod_cast same
  have n0 := Figure.calls_nonneg (qH + 6 * M) (M + 1)
  have ck0 : 0 ≤ checks ((qH : ℝ) + 6 * M) := le_trans (by positivity) (Figure.checks_ge (by positivity))
  simp only [RoundsBack.size, Back.size, same, real] at l ⊢
  generalize calls (qH + 6 * M) (M + 1) = m at n0 l ⊢
  have grow := rises_price.comp (rises_bound n0 (show (0 : ℝ) ≤ 2 ^ (-130.91 : ℝ) by positivity) (show 0 ≤ 0 + m / 2 ^ 256 by positivity) le_rfl)
  have more : 2 ^ (1.21 : ℝ) * x + 2 ^ (-197 : ℝ) + T * (g + 2 * 2 ^ (-200 : ℝ)) ≤ 2 ^ (1.21 : ℝ) * (x + 2 ^ (-176 : ℝ)) + 2 ^ (-197 : ℝ) := by
    have a := mul_le_mul_of_nonneg_right two_le_key (show (0 : ℝ) ≤ 2 ^ (-176 : ℝ) by positivity)
    have b := mul_le_mul T1 (add_le_add_left g1 (2 * 2 ^ (-200 : ℝ))) (by positivity) (by norm_num)
    have d : (128 : ℝ) * (1 / 2 ^ 184 + 2 * 2 ^ (-200 : ℝ)) ≤ 2 * 2 ^ (-176 : ℝ) := by
      rw [e 200 (z := -200) (by norm_num), e 176 (z := -176) (by norm_num)]; norm_num
    linarith [mul_add ((2 : ℝ) ^ (1.21 : ℝ)) x (2 ^ (-176 : ℝ))]
  have k0 : 0 ≤ 2 ^ (1.21 : ℝ) * x + 2 ^ (-197 : ℝ) := by positivity
  have d0 : (0 : ℝ) ≤ g + 2 * 2 ^ (-200 : ℝ) := by positivity
  rw [add_assoc _ g (2 * _)]
  generalize 2 ^ (1.21 : ℝ) * x + 2 ^ (-197 : ℝ) = k at more k0 ⊢
  generalize 2 ^ (1.21 : ℝ) * (x + 2 ^ (-176 : ℝ)) + 2 ^ (-197 : ℝ) = k' at more l
  generalize g + 2 * 2 ^ (-200 : ℝ) = d at more d0 ⊢
  have kk : k ≤ k' := le_trans (le_add_of_nonneg_right (by positivity)) more
  have share : k / T + 0 + d ≤ k' / T := by
    rw [add_zero, le_div_iff₀ T0, add_mul, div_mul_cancel₀ _ T0.ne', mul_comm d]; exact more
  have b0 := (rises_back (show 0 ≤ (p + 2 ^ (-20 : ℝ)) * k by positivity)).nonneg (k / T + 0 + d) (by positivity)
  have b1 : Back.back ((p + 2 ^ (-20 : ℝ)) * k) (k / T + 0 + d) ≤ Back.back ((p + 2 ^ (-20 : ℝ)) * k') (k' / T) := by
    unfold Back.back; gcongr
  have u0 := grow.nonneg _ b0
  have u1 := grow.mono _ _ b0 b1
  generalize price (bound m _ _ 0 (Back.back ((p + _) * k) _)) = u at u0 u1 ⊢
  generalize price (bound m _ _ 0 (Back.back ((p + _) * k') _)) = u' at u1 l
  generalize checks _ = z at ck0 l ⊢
  have low : T * (z + u) ≤ y := le_trans (mul_le_mul (le_mul_of_one_le_left T0.le (one_le_exp (by positivity))) (add_le_add_right u1 _)
    (by positivity) (by positivity)) l
  have s0 : 0 ≤ soundnessError 1 := by unfold soundnessError; positivity
  have f0 : 0 ≤ Moulin.Engine.factor 1 := (exp_pos _).le
  rw [e 135 (z := -135) (by norm_num)]
  have inner : 2 * g + T / 2 ^ 294 + soundnessError 1 + Moulin.Engine.factor 1 * (1 / 2 ^ 135 + g + z + u) ≤
      1.2313 / 2 ^ 131 + 1.001 * (1 / 2 ^ 135 + (z + u)) := by
    have := mul_le_mul_of_nonneg_right c₂ (show 0 ≤ 1 / 2 ^ 135 + g + z + u by positivity)
    linarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_right c₁ T0.le) inner (by positivity) (by positivity)).trans ?_
  have y0 : 0 ≤ T * (z + u) := by positivity
  nlinarith
variable {g p : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1 / 2 ^ 184) (p0 : 0 ≤ p) (p1 : p ≤ 2 ^ (-13 : ℝ))
include g0 g1 p0 p1
theorem few2 : RoundsBack.size 2 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p 0 ≤ 2 ^ (-127.7 : ℝ) :=
  (lift (q := 2 ^ 84 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1 / 2 ^ 174)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131))
    p0 p1 (by positivity) key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 173)) (-174) 0 (-173) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824) (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-128) 0.3 (by norm_num) (by norm_num)))
theorem few17 : RoundsBack.size 17 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p 0 ≤ 2 ^ (-124.6 : ℝ) :=
  (lift (q := 2 ^ 84 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1 / 2 ^ 174)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131))
    p0 p1 (by positivity) key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 173)) (-174) 0 (-173) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824) (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-125) 0.4 (by norm_num) (by norm_num)))
theorem few67 : RoundsBack.size 67 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p 0 ≤ 2 ^ (-122.7 : ℝ) :=
  (lift (q := 2 ^ 84 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1 / 2 ^ 174)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131))
    p0 p1 (by positivity) key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 173)) (-174) 0 (-173) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824) (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-123) 0.3 (by norm_num) (by norm_num)))
theorem few128 : RoundsBack.size 128 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p 0 ≤ 2 ^ (-121.7 : ℝ) :=
  (lift (q := 2 ^ 84 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1 / 2 ^ 174)) (ν := (1 / 2 ^ 159)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.2057 / 2 ^ 131))
    p0 p1 (by positivity) key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 173)) (-174) 0 (-173) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.1302 / 2 ^ 134)) (-134) 0.1433 (-133) 0.824) (step (w := (1.9376 / 2 ^ 131)) (-131) 0.7506 (-130) 0.0458) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-122) 0.3 (by norm_num) (by norm_num)))
theorem many2 : RoundsBack.size 2 (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p 0 ≤ 2 ^ (-123.7 : ℝ) :=
  (lift (q := 2 ^ 128 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1 / 2 ^ 174)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126))
    p0 p1 (by positivity) key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 173)) (-174) 0 (-173) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954) (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-124) 0.3 (by norm_num) (by norm_num)))
theorem many17 : RoundsBack.size 17 (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p 0 ≤ 2 ^ (-120.7 : ℝ) :=
  (lift (q := 2 ^ 128 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1 / 2 ^ 174)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126))
    p0 p1 (by positivity) key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 173)) (-174) 0 (-173) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954) (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-121) 0.3 (by norm_num) (by norm_num)))
theorem many67 : RoundsBack.size 67 (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p 0 ≤ 2 ^ (-118.7 : ℝ) :=
  (lift (q := 2 ^ 128 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1 / 2 ^ 174)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126))
    p0 p1 (by positivity) key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 173)) (-174) 0 (-173) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954) (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-119) 0.3 (by norm_num) (by norm_num)))
theorem many128 : RoundsBack.size 128 (2 ^ 128) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p 0 ≤ 2 ^ (-117.7 : ℝ) :=
  (lift (q := 2 ^ 128 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1 / 2 ^ 174)) (ν := (1.0001 / 2 ^ 127)) (b := (1.0002 / 2 ^ 135)) (r := (1.0538 / 2 ^ 134)) (s := (1.6091 / 2 ^ 126))
    p0 p1 (by positivity) key_zero (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1 / 2 ^ 173)) (-174) 0 (-173) 0) (by norm_num)
    (step (w := (1.6411 / 2 ^ 135)) (-135) 0.4155 (-134) 0.2854) (by norm_num)
    (step (w := (1.0757 / 2 ^ 126)) (-126) 0.0738 (-125) 0.8954) (step (w := (1.1054 / 2 ^ 125)) (-126) 0.9486 (-124) 0.856) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-118) 0.3 (by norm_num) (by norm_num)))
theorem near2 : RoundsBack.size 2 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-124.7 : ℝ) :=
  (lift (q := 2 ^ 84 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.619 / 2 ^ 128)) (r := (1.4231 / 2 ^ 127)) (s := (1.5905 / 2 ^ 127))
    p0 p1 (by positivity) (key_more 128 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.6105 / 2 ^ 128)) (-128) 0.4882 (-127) 0.3125) (by norm_num)
    (step (w := (1.3126 / 2 ^ 127)) (-127) 0.1103 (-126) 0.6077) (by norm_num)
    (step (w := (1.5239 / 2 ^ 127)) (-127) 0.5768 (-126) 0.3923) (step (w := (1.0983 / 2 ^ 126)) (-127) 0.9376 (-125) 0.8654) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-125) 0.3 (by norm_num) (by norm_num)))
theorem near17 : RoundsBack.size 17 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-123.8 : ℝ) :=
  (lift (q := 2 ^ 84 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.5859 / 2 ^ 131)) (r := (1.4097 / 2 ^ 130)) (s := (1.0214 / 2 ^ 129))
    p0 p1 (by positivity) (key_more 128 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.5208 / 2 ^ 131)) (-131) 0.4007 (-130) 0.3952) (by norm_num)
    (step (w := (1.2919 / 2 ^ 130)) (-130) 0.0805 (-129) 0.6307) (by norm_num)
    (step (w := (1.5104 / 2 ^ 130)) (-130) 0.5632 (-129) 0.4051) (step (w := (1.4718 / 2 ^ 129)) (-129) 0.3564 (-128) 0.4425) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-124) 0.2 (by norm_num) (by norm_num)))
theorem near67 : RoundsBack.size 67 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-122.4 : ℝ) :=
  (lift (q := 2 ^ 84 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.8064 / 2 ^ 133)) (r := (1.6397 / 2 ^ 132)) (s := (1.9433 / 2 ^ 131))
    p0 p1 (by positivity) (key_more 128 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.5469 / 2 ^ 133)) (-133) 0.4221 (-132) 0.3707) (by norm_num)
    (step (w := (1.4756 / 2 ^ 132)) (-132) 0.2684 (-131) 0.4388) (by norm_num)
    (step (w := (1.7576 / 2 ^ 132)) (-132) 0.7815 (-131) 0.1864) (step (w := (1.4748 / 2 ^ 130)) (-130) 0.3578 (-129) 0.4396) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-123) 0.6 (by norm_num) (by norm_num)))
theorem near128 : RoundsBack.size 128 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p (2 ^ (-128 : ℝ)) ≤ 2 ^ (-121.6 : ℝ) :=
  (lift (q := 2 ^ 84 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1.1568 / 2 ^ 127)) (ν := (1 / 2 ^ 159)) (b := (1.0699 / 2 ^ 133)) (r := (1.9781 / 2 ^ 133)) (s := (1.5948 / 2 ^ 131))
    p0 p1 (by positivity) (key_more 128 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.6211 / 2 ^ 134)) (-134) 0.4882 (-133) 0.3031) (by norm_num)
    (step (w := (1.75 / 2 ^ 133)) (-133) 0.5128 (-132) 0.1927) (by norm_num)
    (step (w := (1.0606 / 2 ^ 132)) (-132) 0.0518 (-131) 0.9159) (step (w := (1.2358 / 2 ^ 130)) (-130) 0.1022 (-129) 0.6948) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-122) 0.4 (by norm_num) (by norm_num)))
theorem far2 : RoundsBack.size 2 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-106.9 : ℝ) :=
  (lift (q := 2 ^ 84 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.5802 / 2 ^ 110)) (r := (1.35 / 2 ^ 109)) (s := (1.4413 / 2 ^ 109))
    p0 p1 (by positivity) (key_more 110 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.5795 / 2 ^ 110)) (-110) 0.4882 (-109) 0.3406) (by norm_num)
    (step (w := (1.2463 / 2 ^ 109)) (-109) 0.0753 (-108) 0.6826) (by norm_num)
    (step (w := (1.4412 / 2 ^ 109)) (-109) 0.5007 (-108) 0.4728) (step (w := (1.9355 / 2 ^ 109)) (-109) 0.7836 (-108) 0.0473) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-107) 0.1 (by norm_num) (by norm_num)))
theorem far17 : RoundsBack.size 17 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-106.9 : ℝ) :=
  (lift (q := 2 ^ 84 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.4941 / 2 ^ 113)) (r := (1.2836 / 2 ^ 112)) (s := (1.3712 / 2 ^ 112))
    p0 p1 (by positivity) (key_more 110 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.4915 / 2 ^ 113)) (-113) 0.4007 (-112) 0.4233) (by norm_num)
    (step (w := (1.185 / 2 ^ 112)) (-113) 0.9956 (-111) 0.7555) (by norm_num)
    (step (w := (1.3711 / 2 ^ 112)) (-112) 0.4279 (-111) 0.5448) (step (w := (1.8473 / 2 ^ 112)) (-112) 0.7115 (-111) 0.1146) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-107) 0.1 (by norm_num) (by norm_num)))
theorem far67 : RoundsBack.size 67 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-106.9 : ℝ) :=
  (lift (q := 2 ^ 84 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.5265 / 2 ^ 115)) (r := (1.3144 / 2 ^ 114)) (s := (1.4045 / 2 ^ 114))
    p0 p1 (by positivity) (key_more 110 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.517 / 2 ^ 115)) (-115) 0.4221 (-114) 0.3988) (by norm_num)
    (step (w := (1.2134 / 2 ^ 114)) (-114) 0.0255 (-113) 0.7212) (by norm_num)
    (step (w := (1.4044 / 2 ^ 114)) (-114) 0.4621 (-113) 0.5101) (step (w := (1.8964 / 2 ^ 114)) (-114) 0.7462 (-113) 0.0768) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-107) 0.1 (by norm_num) (by norm_num)))
theorem far128 : RoundsBack.size 128 (2 ^ 84) (2 ^ 64) (2 ^ (-130.91 : ℝ)) g p (2 ^ (-110 : ℝ)) ≤ 2 ^ (-106.9 : ℝ) :=
  (lift (q := 2 ^ 84 - 3 * 2 ^ 64) (by norm_num) (by norm_num) (by norm_num) g0 g1 p0 (by positivity) (chain (K := (1.1568 / 2 ^ 109)) (ν := (1 / 2 ^ 159)) (b := (1.6083 / 2 ^ 116)) (r := (1.3868 / 2 ^ 115)) (s := (1.4821 / 2 ^ 115))
    p0 p1 (by positivity) (key_more 110 (by norm_num)) (by norm_num) (by norm_num [calls]) (by norm_num) (step (w := (1.5897 / 2 ^ 116)) (-116) 0.4882 (-115) 0.3313) (by norm_num)
    (step (w := (1.2802 / 2 ^ 115)) (-115) 0.1008 (-114) 0.6438) (by norm_num)
    (step (w := (1.482 / 2 ^ 115)) (-115) 0.5395 (-114) 0.4325) (step (w := (1.0025 / 2 ^ 114)) (-115) 0.824 (-113) 0.9975) le_rfl)).trans
    (le_trans (by norm_num [poly]) (under (-107) 0.1 (by norm_num) (by norm_num)))
omit g0 g1 p0 p1 in
set_option exponentiation.threshold 600 in
theorem _root_.Graupel.Adaptive.Keygen.RoundsBack.figures : RoundsBack.Figures := by
  refine ⟨fun q M m a b c => ?_, fun g p g0 g1 p0 p1 => ?_⟩
  · have a : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast a
    have b : (M : ℝ) ≤ 2 ^ 64 := by exact_mod_cast b
    have c : (m : ℝ) ≤ 2 ^ 64 := by exact_mod_cast c
    unfold Rounds.tosses Keygen.Links.guesses
    refine le_trans (b := 6 * (2 ^ 128 + 390 * 2 ^ 64) ^ 2 / 2 ^ 512 + (128 * 2 ^ 64 / 2 ^ 256 + 3 * (2 ^ 128 + 256 * 2 ^ 64) ^ 2 / 2 ^ 512))
      (by gcongr) (by norm_num)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨⟨few2 g0 g1 p0 p1, many2 g0 g1 p0 p1, near2 g0 g1 p0 p1, far2 g0 g1 p0 p1⟩,
    ⟨few17 g0 g1 p0 p1, many17 g0 g1 p0 p1, near17 g0 g1 p0 p1, far17 g0 g1 p0 p1⟩,
    ⟨few67 g0 g1 p0 p1, many67 g0 g1 p0 p1, near67 g0 g1 p0 p1, far67 g0 g1 p0 p1⟩,
    few128 g0 g1 p0 p1, many128 g0 g1 p0 p1, near128 g0 g1 p0 p1, far128 g0 g1 p0 p1⟩
end Graupel.Adaptive.Keygen.Back.Size.Messages
