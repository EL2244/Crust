import Glaze.Game.Quantum.Proof.Joined.SizesTerms
import Glaze.Game.Proof.Fixed.Top
/-! # The join with the engine: the roots of the terms add up -/
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Game.Quantum.Joining
open Common Real JointTest _root_.Quantum
open Argument.Numbers (root_le cast_le)

/-- A power just below 1 costs a small factor on a value of at least `2⁻ᵏ`. -/
theorem power_le {x y : ℝ} (x0 : 0 ≤ x) (h : x ≤ y) (k : ℕ) (low : 1 / 2 ^ k ≤ y) {c : ℝ} (hc : k * 0.6932 / 16384 ≤ c) (c1 : c < 1) :
    x ^ (1 - 1 / 16384 : ℝ) ≤ y / (1 - c) := by
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) low
  refine (rpow_le_rpow x0 h (by norm_num)).trans ?_
  rw [rpow_sub y0, rpow_one]
  refine div_le_div_of_nonneg_left y0.le (by linarith) (le_trans ?_ (rpow_le_rpow (by positivity) low (by norm_num)))
  rw [rpow_def_of_pos (by positivity), one_div, log_inv, log_pow]
  refine le_trans ?_ (add_one_le_exp _)
  have := mul_le_mul_of_nonneg_left (log_two_lt_d9.le.trans (show _ ≤ (0.6932 : ℝ) by norm_num)) (Nat.cast_nonneg (α := ℝ) k)
  linarith
/-- The roots of the parts add up, through the factor and the power for the samplers. -/
theorem roots_add {B K p r p' r' t f s : ℝ} (hK : 2⁻¹ ^ 192 ≤ K) (p0 : 0 ≤ p) (r0 : 0 ≤ r) (r0' : 0 ≤ r') (f0 : 0 ≤ f)
    (hB : B + p' ≤ K + 1.08 / 2 ^ 63) (hr : r' ≤ 42.153 / 2 ^ 32) (hf : f ≤ exp 0.05155) (ht : t + s ≤ 1 / 2 ^ 120) :
    √(t + f * ((√(B + (p + p')) + (r + r')) ^ 2) ^ (1 - 1 / 16384 : ℝ) + s) ≤
      √(2 ^ (0.09 : ℝ) * K) + 1.027 * (r + √p) ^ (1 - 1 / 16384 : ℝ) + 45 / 2 ^ 32 := by
  have K0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  set θ : ℝ := 1 - 1 / 16384 with hθ
  have θ0 : 0 ≤ θ := by norm_num [hθ]
  have θ1 : θ ≤ 1 := by norm_num [hθ]
  set u := √(B + (p + p')) + (r + r')
  have u0 : 0 ≤ u := by positivity
  have hu : u ≤ √K + (r + √p) + 43.623 / 2 ^ 32 := by
    have a : √(B + (p + p')) ≤ √K + √p + √(1.08 / 2 ^ 63) := (sqrt_le_sqrt (show _ ≤ K + p + 1.08 / 2 ^ 63 by linarith)).trans
      ((sqrt_add_le' (by positivity) (by positivity)).trans (add_le_add_left (sqrt_add_le' K0.le p0) _))
    have b : √(1.08 / 2 ^ 63) ≤ 1.47 / 2 ^ 32 := root_le (by positivity) (by norm_num)
    simp only [u]; linarith
  clear_value u θ
  have split : u ^ θ ≤ √K ^ θ + (r + √p) ^ θ + (43.623 / 2 ^ 32) ^ θ :=
    (rpow_le_rpow u0 hu θ0).trans ((rpow_add_le_add_rpow (by positivity) (by positivity) θ0 θ1).trans
      (add_le_add_left (rpow_add_le_add_rpow (by positivity) (by positivity) θ0 θ1) _))
  have f1 : √f ≤ 1.0262 := root_le (by norm_num) (hf.trans (Fixed.exp_le_of (by norm_num) (by norm_num) (by norm_num)))
  have sq (v : ℝ) (v0 : 0 ≤ v) : (v ^ 2) ^ θ = (v ^ θ) ^ 2 := by
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul v0, ← rpow_mul v0, mul_comm]
  have main : √(t + f * (u ^ 2) ^ θ + s) ≤ √f * u ^ θ + 1 / 2 ^ 60 := by
    have w0 := rpow_nonneg u0 θ
    rw [sq u u0]
    generalize u ^ θ = w at w0 ⊢
    refine (sqrt_le_sqrt (show _ ≤ f * w ^ 2 + 1 / 2 ^ 120 by linarith only [ht])).trans
      ((sqrt_add_le' (mul_nonneg f0 (sq_nonneg w)) (by norm_num)).trans (add_le_add (le_of_eq ?_) (root_le (by norm_num) (by norm_num))))
    rw [sqrt_mul f0, sqrt_sq w0]
  have key : √f * √K ^ θ ≤ √(2 ^ (0.09 : ℝ) * K) := le_sqrt_of_sq_le (by
    rw [mul_pow, sq_sqrt f0, ← sq _ (sqrt_nonneg K), sq_sqrt K0.le, hθ]
    exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans (Proof.power_loss (a := 1 / 16384)
      (by rwa [Proof.bits_lit, one_div, ← inv_pow]) (by norm_num) (by linarith [log_two_gt_d9, log_two_lt_d9])))
  have small := power_le (x := 43.623 / 2 ^ 32) (by positivity) le_rfl 27 (by norm_num) (c := 0.00115) (by norm_num) (by norm_num)
  rw [← hθ] at small
  have a := mul_le_mul_of_nonneg_left split (sqrt_nonneg f)
  have b : √f * (r + √p) ^ θ ≤ 1.027 * (r + √p) ^ θ := mul_le_mul_of_nonneg_right (f1.trans (by norm_num)) (by positivity)
  have c : √f * (43.623 / 2 ^ 32) ^ θ ≤ 1.0262 * (43.623 / 2 ^ 32 / (1 - 0.00115)) := mul_le_mul f1 small (by positivity) (by norm_num)
  have e : (1.0262 * (43.623 / 2 ^ 32 / (1 - 0.00115)) + 1 / 2 ^ 60 : ℝ) ≤ 45 / 2 ^ 32 := by norm_num
  rw [mul_add, mul_add] at a
  linarith

theorem counts_le {h M : ℕ} (hh : h ≤ 2 ^ 96) (hM : M ≤ 2 ^ 73) : h + 2 ^ 21 * M ≤ 2 ^ 97 ∧ 2 ^ 5 * M ≤ 2 ^ 78 ∧ 2 ^ 17 * (2 ^ 5 * M + 1) ≤ 2 ^ 96 ∧
    2 ^ 6 * M ≤ 2 ^ 79 ∧ 2 ^ 25 * (2 ^ 5 * M + 1) ≤ 2 ^ 104 ∧ 0 + 2 ^ 16 * (2 ^ 6 * M + 1) ≤ 2 ^ 180 := by omega
variable {n : Numbers} {Qr q d h M N m : ℕ} {x : ℝ}
/-- The terms of pool and sessions, and the bound over the ideal check. -/
theorem layers_le (c : n.extracted.realized.AtCaps) (hs : 0 ≤ n.spill) (hr : Qr ≤ 2 ^ 64) (hq : q ≤ 2 ^ 128) (hd : d ≤ 2 ^ 64) (hh : h ≤ 2 ^ 96)
    (hM : M ≤ 2 ^ 73) (hN : N ≤ 20) (hm : m ≤ 7) (hx : 0 ≤ x) :
    bound (lowered n M) (lowGains q d h M) m x + (poolPlain q (h + 2 ^ 21 * M) (2 ^ 5 * M) N Qr + plainTerm (lowered n M) (lowGains q d h M) m +
      poolLoss { n with q := 2 ^ 25 * (2 ^ 5 * M + 1), qM := 2 ^ 5 * M } Qr N) ≤
      2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + 2⁻¹ ^ 180) + 1.08 / 2 ^ 63 ∧
    poolRoot q d (h + 2 ^ 21 * M) (2 ^ 5 * M) N Qr + rootTerm (lowered n M) (lowGains q d h M) m ≤ 42.153 / 2 ^ 32 := by
  obtain ⟨h', M', z, qM, own, calls⟩ := counts_le hh hM
  have H := reads_le h' M'
  have b : bound (lowered n M) (lowGains q d h M) m x ≤ 1 / 2 ^ 89 + 2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + 2⁻¹ ^ 180) :=
    bound_le (n := { n with q := 0, qM := 2 ^ 6 * M }) hq hd H z qM hm
      ⟨c.figures, c.counts.1, c.counts.2.1, c.counts.2.2.1, c.counts.2.2.2.1, calls, c.counts.2.2.2.2.2⟩ hx hs
  have p₁ := poolPlain_le hq h' M' hN hr
  have p₂ : plainTerm (lowered n M) (lowGains q d h M) m ≤ 1 / 2 ^ 120 := plainTerm_le hq hd H z qM hm
  have p₃ := poolLoss_le (n := { n with q := 2 ^ 25 * (2 ^ 5 * M + 1), qM := 2 ^ 5 * M }) hN hr c.counts.1 own M'
  have r₂ : rootTerm (lowered n M) (lowGains q d h M) m ≤ 11.166 / 2 ^ 32 := rootTerm_le hq hd hm
  have e : (1 / 2 ^ 89 + (1.002 / 2 ^ 63 + 1 / 2 ^ 120 + 0.077 / 2 ^ 63) : ℝ) ≤ 1.08 / 2 ^ 63 := by norm_num
  exact ⟨(add_le_add b (add_le_add (add_le_add p₁ p₂) p₃)).trans ((add_right_comm ..).trans_le ((add_le_add_left e _).trans_eq (add_comm ..))),
    (add_le_add (poolRoot_le hq hd h' M' hN hr) r₂).trans (by norm_num)⟩
theorem factor_le {a : ℕ} (ha : a ≤ 2 ^ 72 * 20) : exp (a * price (2⁻¹ ^ 44)) ≤ exp 0.05155 := by
  have a' : (a : ℝ) ≤ 2 ^ 72 * 20 := by exact_mod_cast ha
  have d' := Fixed.rpow_le_of (x := -0.6) (y := 0.6598) 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine exp_le_exp.2 ((mul_le_mul a' Fixed.priceFigures.1 (Fixed.price_nonneg _) (by positivity)).trans ?_)
  rw [show (-80.6 : ℝ) = -0.6 - (80 : ℕ) by norm_num, Fixed.split_rpow]
  exact le_trans (b := (2 ^ 72 * 20 * (0.6598 * 2⁻¹ ^ 80) : ℝ)) (by gcongr) (by norm_num)
theorem key_low (hs : 0 ≤ n.spill) (hx : 0 ≤ x) : (2⁻¹ : ℝ) ^ 192 ≤ x + n.Qa * n.spill + 2⁻¹ ^ 180 :=
  le_add_of_nonneg_of_le (by positivity) (by norm_num)
/-- The bound over exact draws, through the samplers' term, factor and power. -/
theorem redrawn_le (c : n.extracted.realized.AtCaps) (hs : 0 ≤ n.spill) (hr : Qr ≤ 2 ^ 64) (hq : q ≤ 2 ^ 128) (hd : d ≤ 2 ^ 64) (hh : h ≤ 2 ^ 96)
    (hM : M ≤ 2 ^ 73) (hN : N ≤ 20) (hm : m ≤ 7) (hx : 0 ≤ x) {a : ℕ} (ha : a ≤ 2 ^ 72 * 20) {s : ℝ} (s1 : s ≤ 1 / 2 ^ 121) :
    √(redrawn a (2⁻¹ ^ 209) 16384 (price (2⁻¹ ^ 44)) (wholeBound n Qr q d h M N m x) + s) ≤ keyRoot n x +
      1.027 * (proofRoot q d h (2 ^ 5 * M) (N * n.Qa) + √(proofPlain q d h (2 ^ 5 * M) (N * n.Qa))) ^ (1 - 1 / 16384 : ℝ) + 45 / 2 ^ 32 := by
  obtain ⟨l₁, l₂⟩ := layers_le c hs hr hq hd hh hM hN hm hx
  have a' : (a : ℝ) ≤ 2 ^ 72 * 20 := by exact_mod_cast ha
  have t : 2⁻¹ ^ 219 + (a : ℝ) * 2⁻¹ ^ 209 + s ≤ 1 / 2 ^ 120 :=
    (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right a' (pow_nonneg (by norm_num) _)) _) s1).trans (by norm_num)
  have k1 : 1 ≤ 2 ^ (0.47 : ℝ) * n.R := one_le_mul_of_one_le_of_one_le (one_le_rpow one_le_two (by norm_num)) c.counts.2.2.2.2.2
  have y1 : (2⁻¹ : ℝ) ^ 192 ≤ max (2⁻¹ ^ 192) (x + n.Qa * n.spill + 2⁻¹ ^ 180) := le_max_left ..
  have r0 : 0 ≤ rootTerm (lowered n M) (lowGains q d h M) m := rootTerm_nonneg
  have main := roots_add (p := proofPlain q d h (2 ^ 5 * M) (N * n.Qa)) (r := proofRoot q d h (2 ^ 5 * M) (N * n.Qa))
    (y1.trans (le_mul_of_one_le_left ((pow_nonneg (by norm_num) _).trans y1) k1)) proofPlain_nonneg proofRoot_nonneg
    (add_nonneg poolRoot_nonneg r0) (exp_pos _).le l₁ l₂ (factor_le ha) t
  have e (y : ℝ) : (2 : ℝ) ^ (0.09 : ℝ) * (2 ^ (0.47 : ℝ) * n.R * y) = 2 ^ (0.56 : ℝ) * n.R * y := by
    rw [← mul_assoc, ← mul_assoc, ← rpow_add two_pos]; norm_num
  rw [e, max_eq_right (key_low hs hx)] at main
  unfold redrawn wholeBound wholePlain wholeRoot keyRoot
  simpa only [add_assoc] using main
theorem argument_power {cap : ℕ} (hq : q ≤ 2 ^ 96) (hd : d ≤ 2 ^ 64) (hh : h ≤ 2 ^ 96) (hm : m ≤ 2 ^ 78) (hc : cap ≤ 2 ^ 77) :
    1.027 * (proofRoot q d h m cap + √(proofPlain q d h m cap)) ^ (1 - 1 / 16384 : ℝ) ≤ 1.3156 / 2 ^ 15 :=
  (mul_le_mul_of_nonneg_left (power_le (add_nonneg proofRoot_nonneg (sqrt_nonneg _)) (argument_le hq hd hh hm hc) 15 (by norm_num) (c := 0.00064)
    (by norm_num) (by norm_num)) (by norm_num)).trans (by norm_num)
end Glaze.Game.Quantum.Joining
