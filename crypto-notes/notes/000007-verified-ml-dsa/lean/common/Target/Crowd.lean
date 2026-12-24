import Target.Mass
import Orc.Octets
/-! Bernoulli bounds on powers of rationals, and an inequality between powers that follows from them. -/
namespace MlDsa.Target.Cr
open Skel Skel.Dist Classical
open Problems (unifT)
open FinSum (FinT univ card)

theorem bern {y : Rat} (h : -1 ≤ y) (k : Nat) : 1 + k * y ≤ (1 + y) ^ k := by
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih =>
    have a := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + y by grind)
    have b : 0 ≤ (k : Rat) * (y * y) := Rat.mul_nonneg Rat.natCast_nonneg (by
      rcases Rat.le_total (a := 0) (b := y) with e | e
      · exact Rat.mul_nonneg e e
      · have := Rat.mul_nonneg (a := -y) (b := -y) (by grind) (by grind); grind)
    rw [Rat.pow_succ, Rat.natCast_add]
    simp only [Rat.natCast_ofNat]
    grind
theorem bern_up {y : Rat} (h : 0 ≤ y) (k : Nat) : (1 + y) ^ k * (1 - k * y) ≤ 1 := by
  induction k with
  | zero => simp [Rat.pow_zero]; grind
  | succ k ih =>
    have p : 0 ≤ (1 + y) ^ k := Rat.pow_nonneg (by grind)
    have b : 0 ≤ ((k : Rat) + 1) * (y * y) := Rat.mul_nonneg (by have : (0 : Rat) ≤ k := Rat.natCast_nonneg; grind) (Rat.mul_nonneg h h)
    have c := Rat.mul_nonneg p b
    rw [Rat.pow_succ, Rat.natCast_add]
    simp only [Rat.natCast_ofNat]
    grind
theorem gap {x y z : Rat} {n b m j S M K : Nat} (x0 : 0 ≤ x) (x1 : x < 1) (y0 : 0 ≤ y) (hy : b * y = x) (z0 : 0 ≤ z) (hz : 1 ≤ M * z)
    (hS : 1 + z ≤ (1 + x) * (1 - S * (x * x))) (hn : n ≤ b * (m + 1)) (hm : m + 1 ≤ S * (j + 1)) (hj : M * K ≤ j + 1) :
    (1 + y) ^ n * 2 ^ K ≤ (1 + x) ^ (m + j + 1 + 1) := by
  have xx := Rat.mul_nonneg x0 x0
  have x2 : x * x ≤ x := by have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt x1) x0; grind
  have v0 : 0 < 1 - x * x := by grind
  have wv := Rat.inv_mul_cancel _ (Rat.ne_of_gt v0)
  have w0 := Rat.le_of_lt (Rat.inv_pos.2 v0)
  generalize (1 - x * x)⁻¹ = w at wv w0
  have w1 : 1 ≤ w := by have := Rat.mul_nonneg w0 xx; grind
  have a1 := bern_up y0 b
  rw [hy] at a1
  have a0 : 0 ≤ (1 + y) ^ b := Rat.pow_nonneg (by grind)
  have a2 : (1 + y) ^ b ≤ (1 + x) * w := by
    have := Rat.mul_le_mul_of_nonneg_right a1 (Rat.mul_nonneg (show 0 ≤ 1 + x by grind) w0)
    generalize (1 + y) ^ b = a at this
    have e : a * (1 - x) * ((1 + x) * w) = a * (w * (1 - x * x)) := by grind
    rw [e, wv] at this
    grind
  have b1 : (1 + y) ^ n ≤ (1 + x) ^ (m + 1) * (w ^ S) ^ (j + 1) := by
    refine Rat.le_trans (pow_le_pow_right (by grind) hn) ?_
    rw [pow_mul', ← pow_mul' w]
    refine Rat.le_trans (pow_le_pow_left a0 a2 _) ?_
    rw [mul_pow']
    exact Rat.mul_le_mul_of_nonneg_left (pow_le_pow_right w1 hm) (Rat.pow_nonneg (by grind))
  have b2 : (2 : Rat) ^ K ≤ (1 + z) ^ (j + 1) := by
    have := bern (y := z) (by grind) M
    refine Rat.le_trans (pow_le_pow_left (b := (1 + z) ^ M) (by decide) (by grind) K) ?_
    rw [← pow_mul']
    exact pow_le_pow_right (by grind) hj
  have ws : 0 ≤ w ^ S := Rat.pow_nonneg w0
  have b3 : w ^ S * (1 + z) ≤ 1 + x := by
    have c := bern (y := -(x * x)) (by grind) S
    have d : w ^ S * (1 + -(x * x)) ^ S = 1 := by
      rw [← mul_pow', show w * (1 + -(x * x)) = 1 by grind, one_pow']
    have e := Rat.mul_le_mul_of_nonneg_left c ws
    rw [d] at e
    have f := Rat.mul_le_mul_of_nonneg_left hS ws
    have g := Rat.mul_le_mul_of_nonneg_left e (show 0 ≤ 1 + x by grind)
    generalize w ^ S = u at f g
    grind
  refine Rat.le_trans (mul_le_mul' b1 b2 (Rat.pow_nonneg (by grind)) (Rat.pow_nonneg (by decide))) ?_
  rw [Rat.mul_assoc, ← mul_pow', show m + j + 1 + 1 = (m + 1) + (j + 1) by omega, pow_add' _ (m + 1)]
  exact Rat.mul_le_mul_of_nonneg_left (pow_le_pow_left (Rat.mul_nonneg ws (by grind)) b3 _) (Rat.pow_nonneg (by grind))

end MlDsa.Target.Cr
