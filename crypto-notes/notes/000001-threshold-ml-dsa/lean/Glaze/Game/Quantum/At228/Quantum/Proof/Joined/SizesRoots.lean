import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.SizesTerms
import Glaze.Game.Quantum.At228.Proof.Fixed.Top
import Glaze.Game.Quantum.Proof.Joined.SizesRoots
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Sizes
/-! # The join with the engine: the roots of the terms add up -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (keyRoot lowGains lowered rootTerm)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Numbers
export Glaze.Game.Quantum.Argument.Numbers (cast_le root_le)
end Glaze.Game.At228.Quantum.Argument.Numbers
namespace Glaze.Game.At228.Quantum.Joining
export Glaze.Game.Quantum.Joining (factor_le key_low layers_le poolRoot_nonneg power_le rootTerm_nonneg roots_add)
end Glaze.Game.At228.Quantum.Joining
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Game.At228.Quantum.Joining
open Common Real JointTest _root_.Quantum
open Argument.Numbers (root_le cast_le)

variable {n : Numbers} {Qr q d h M N m : ℕ} {x : ℝ}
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
theorem argument_power {cap : ℕ} (hq : q ≤ 2 ^ 128) (hd : d ≤ 2 ^ 64) (hh : h ≤ 2 ^ 96) (hm : m ≤ 2 ^ 78) (hc : cap ≤ 2 ^ 77) :
    1.027 * (proofRoot q d h m cap + √(proofPlain q d h m cap)) ^ (1 - 1 / 16384 : ℝ) ≤ 3.2385 / 2 ^ 18 :=
  (mul_le_mul_of_nonneg_left (power_le (add_nonneg proofRoot_nonneg (sqrt_nonneg _)) (Argument.both_small hq hd (by omega) (by omega) (by omega)) 17 (by norm_num) (c := 0.00072)
    (by norm_num) (by norm_num)) (by norm_num)).trans (by norm_num)
end Glaze.Game.At228.Quantum.Joining
