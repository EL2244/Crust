import Model.Lighter.Ana
import Model.Skel.Compose
/-! Two bounds on powers, from Bernoulli's inequality. -/
namespace Lighter
open Skel
theorem pow_two_stage {a z w : Rat} {n0 n1 : Nat} (ha : 0 ≤ a) (haz : a ≤ 1 + z) (hz : 0 ≤ z) (hw : 0 ≤ w) (h : 1 ≤ w * (1 - n0 * z)) :
    a ^ (n0 * n1) ≤ w ^ n1 := by
  have b := bernoulli hz n0
  have p : 0 ≤ (1 + z) ^ n0 := Rat.pow_nonneg (by grind)
  have c : (1 + z) ^ n0 ≤ w := by
    have u := Rat.mul_le_mul_of_nonneg_left h p
    have v := Rat.mul_le_mul_of_nonneg_left b hw
    grind
  rw [pow_mul']
  exact pow_le_pow_left (Rat.pow_nonneg ha) (Rat.le_trans (pow_le_pow_left ha haz n0) c) n1
theorem F_pow {m : Nat} (h : (m : Rat) * (1 / 2 ^ 81) ≤ 1 / 2) : (1 + 1 / 2 ^ 81 : Rat) ^ m ≤ 1 + 2 * (m * (1 / 2 ^ 81)) := by
  have x0 : (0 : Rat) ≤ 1 / 2 ^ 81 := by decide +kernel
  generalize (1 / 2 ^ 81 : Rat) = x at *
  have b := bernoulli x0 m
  have p : 0 ≤ (1 + x) ^ m := Rat.pow_nonneg (by grind)
  have m0 : 0 ≤ (m : Rat) * x := Rat.mul_nonneg Rat.natCast_nonneg x0
  generalize (m : Rat) * x = u at *
  generalize (1 + x) ^ m = P at *
  have c : P ≤ 2 := by
    have := Rat.mul_le_mul_of_nonneg_left h p
    grind
  have := Rat.mul_le_mul_of_nonneg_right c m0
  grind
end Lighter
