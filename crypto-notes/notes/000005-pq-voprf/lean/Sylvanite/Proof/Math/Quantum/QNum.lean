import Sylvanite.Proof.Math.Quantum.ChainSuites
import Sylvanite.Proof.Math.Quantum.OmuNum
import Sylvanite.Proof.Math.Quantum.ViaZero
/-! The extraction error in closed form. -/
open ENNReal
namespace Sylvanite.Nizk
open Quantum

theorem rt_mul_le {a : ℕ} {b x : ℝ≥0∞} (h : (a : ℝ≥0∞) ≤ b ^ 2) : rt (a * x) ≤ b * rt x := by
  rw [rt_mul]; gcongr; exact (rt_mono h).trans (rt_of_sq _).le

theorem dl192_sq_le {cc cv T n U : ℕ} (h : T + (cc + cv) * n ≤ U) :
    dl192 cc cv T n ^ 2 ≤ 34 * U ^ 2 / 2 ^ num(level) + U ^ 3 / 2 ^ num(digestBits - 13) := by
  rcases Nat.eq_zero_or_pos U with rfl | hU
  · have : T = 0 ∧ cc * n = 0 ∧ cv * n = 0 := by rw [add_mul] at h; omega
    simp [dl192_eq, this.1, this.2.1, this.2.2]
  rw [add_mul] at h
  have h1 : dl192 cc cv T n ≤ 4 * U * rt (2 * (2 ^ num(level))⁻¹) + 20 * U * rt (U * (2 ^ num(digestBits))⁻¹) := by
    rw [dl192_eq, mul_add, div_eq_mul_inv, div_eq_mul_inv]
    have a : 4 * T + cc * n ≤ 4 * U := by omega
    have b : 2 * T + cv * n ≤ 2 * U := by omega
    have c : 3 * T + (cc + cv) * n ≤ 3 * U := by rw [add_mul]; omega
    have d : 3 * (3 * T + (cc + cv) * n) + 2 ≤ 11 * U := by omega
    have c' : rt (2 * (((3 * T + (cc + cv) * n : ℕ) : ℝ≥0∞) * (2 ^ num(digestBits))⁻¹)) ≤
        (5 / 2) * rt (U * (2 ^ num(digestBits))⁻¹) := by
      refine (rt_mono (?_ : _ ≤ ((6 : ℕ) : ℝ≥0∞) * (U * (2 ^ num(digestBits))⁻¹))).trans (rt_mul_le ?_)
      · grw [c]; exact le_of_eq (by push_cast; ring)
      · rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; norm_num
    have d' : rt (2 * (((3 * (3 * T + (cc + cv) * n) + 2 : ℕ) : ℝ≥0∞) * (2 ^ num(digestBits))⁻¹)) ≤
        5 * rt (U * (2 ^ num(digestBits))⁻¹) := by
      refine (rt_mono (?_ : _ ≤ ((22 : ℕ) : ℝ≥0∞) * (U * (2 ^ num(digestBits))⁻¹))).trans
        (rt_mul_le (by norm_num))
      grw [d]; exact le_of_eq (by push_cast; ring)
    grw [rt_add_le, c', d', a, b]
    have : (4 : ℝ≥0∞) * (5 / 2) = 10 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]; norm_num
    refine le_of_eq ?_
    push_cast
    calc _ = 4 * U * rt (2 * (2 ^ num(level))⁻¹) + (4 * (5 / 2) + 10) * U * rt (U * (2 ^ num(digestBits))⁻¹) := by ring
      _ = _ := by rw [this]; norm_num
  rw [← ENNReal.mul_le_mul_iff_right (a := 16) (by simp) (by simp)]
  grw [h1, add_sq_le_17, mul_pow, mul_pow, mul_pow, mul_pow, rt_sq, rt_sq]
  rw [mul_add, div_eq_mul_inv, div_eq_mul_inv]
  refine add_le_add (le_of_eq (by ring)) ?_
  grw [← two_pow_inv_le (a := num(digestBits)) (b := num(digestBits - 13)) (2 ^ 13) 13 le_rfl rfl]
  calc _ = U ^ 3 * (272 * 20 ^ 2) * ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ := by ring
    _ ≤ U ^ 3 * (16 * 2 ^ 13) * ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ := by
      gcongr U ^ 3 * ?_ * _; norm_num
    _ = _ := by ring

end Sylvanite.Nizk
