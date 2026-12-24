import Sylvanite.Proof.Math.Quantum.PrfPwMain
import Sylvanite.Proof.Math.Quantum.PrfNum
import Sylvanite.Spec.Final.QClaimsSearch
/-! The bound on search games in closed form. -/
open ENNReal
namespace Sylvanite
open Quantum Suite Seeding
set_option maxRecDepth 8000

theorem search_closed {S : Suite} {w p : ℝ≥0∞} (hw : w ≤ (2 ^ num(fpBits - 1))⁻¹)
    (hl : 2 ^ num(digestBits) ≤ S.P.l * (5 * 2 ^ num(digestBits - level - 3))) (hn : S.P.nMain ≤ 256) {q qE qV T : ℕ}
    (hT : q + 2 ^ 9 * (qE + 1) + 2 * qV ≤ T) :
    QPrf.searchBound S w (64 * w) p q qE qV ≤ Final.guessed p T := by
  have h1 : (1 : ℝ≥0∞) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have t2 : (T : ℝ≥0∞) ≤ T ^ 2 := le_self_pow₀ h1 two_ne_zero
  have t3 : (T : ℝ≥0∞) ^ 3 ≤ (T ^ 2) ^ 2 := by rw [← pow_mul]; gcongr; norm_num
  have c (a b : ℕ) (h : a ≤ b) : (a : ℝ≥0∞) ≤ b := by exact_mod_cast h
  have n1 : S.P.nMain * qE ≤ 256 * qE := Nat.mul_le_mul_right _ hn
  have hl' : (S.P.l : ℝ≥0∞)⁻¹ ≤ (2 ^ num(level))⁻¹ :=
    ENNReal.inv_le_inv.2 (by exact_mod_cast (by omega : 2 ^ num(level) ≤ S.P.l))
  have k : rt (QPrf.clashErr S (64 * w) q qE qV) ≤ T ^ 2 * (2 ^ num(fpBits / 2 - 5))⁻¹ :=
    rt_le_pow _ 512 num(fpBits - 1) num(fpBits / 2 - 5) num(fpBits % 2 + 9) (by
      grw [QPrf.clashErr, hw, c _ T (by rw [mul_comm qE]; omega), t3]
      exact le_of_eq (by ring)) (by norm_num) rfl
  have z : rt (QPrf.zeroErr (q + qE + 2 * qV) w (64 * w)) ≤ T ^ 2 * (2 ^ num(fpBits / 2 - 7))⁻¹ := by
    refine rt_le_pow _ 536 num(fpBits - 1) num(fpBits / 2 - 7) num(fpBits % 2 + 13) ?_ (by norm_num) rfl
    grw [QPrf.zeroErr, c (q + qE + 2 * qV + 2) T (by omega), hw, ← t3]
    calc _ ≤ 8 * (T : ℝ≥0∞) ^ 2 * (T * (3 * (2 ^ num(fpBits - 1))⁻¹) + T * (64 * (2 ^ num(fpBits - 1))⁻¹)) := by
          gcongr _ * (?_ + _); exact le_mul_of_one_le_left' h1
      _ = _ := by ring
  have o : Points.openErr (3 * q) (S.P.nMain * qE) w ≤ T ^ 2 * (2 ^ num(fpBits / 2 - 12))⁻¹ := by
    have x1 : rt (2 * (S.P.nMain * qE : ℕ) * w) ≤ T * (2 ^ num(fpBits / 2 - 7))⁻¹ :=
      rt_le_pow _ 2 num(fpBits - 1) num(fpBits / 2 - 7) num(fpBits % 2 + 13) (by grw [c _ T (by omega), hw, t2]; exact le_of_eq (by ring))
        (by norm_num) rfl
    have x2 : rt (8 * ((3 * q : ℕ) + (S.P.nMain * qE : ℕ)) * w) ≤ T * (2 ^ num(fpBits / 2 - 7))⁻¹ :=
      rt_le_pow _ 32 num(fpBits - 1) num(fpBits / 2 - 7) num(fpBits % 2 + 13) (by
        grw [c (S.P.nMain * qE) T (by omega), c (3 * q) (3 * T) (by omega), hw, ← t2]
        exact le_of_eq (by push_cast; ring)) (by norm_num) rfl
    grw [Points.openErr, x1, x2, c (3 * q) (3 * T) (by omega),
      ← two_pow_inv_le (a := num(fpBits / 2 - 7)) (b := num(fpBits / 2 - 12)) 30 5 (by norm_num) rfl]
    exact le_of_eq (by push_cast; ring)
  have r1 : rt (S.P.l : ℝ≥0∞)⁻¹ ≤ 1 * (2 ^ num(level / 2))⁻¹ :=
    rt_le_pow _ 1 num(level) num(level / 2) 0 (by simpa using hl') (by norm_num) rfl
  have r2 : ((qE + 1 : ℕ) : ℝ≥0∞) * rt ((q + qE : ℕ) / ((qE + 1 : ℕ) : ℝ≥0∞) * (S.P.l : ℝ≥0∞)⁻¹) ≤
      T * (2 ^ num(level / 2 + 4))⁻¹ := by
    rw [← rt_sq_mul]
    refine rt_le_pow _ 1 num(level + 8) num(level / 2 + 4) 0 ?_ (by norm_num) rfl
    have e : ((qE + 1 : ℕ) : ℝ≥0∞) * ((q + qE : ℕ) / ((qE + 1 : ℕ) : ℝ≥0∞)) = (q + qE : ℕ) :=
      ENNReal.mul_div_cancel (by simp) (by simp)
    have : (2 : ℝ≥0∞) ^ 8 * (2 ^ num(level + 8))⁻¹ = (2 ^ num(level))⁻¹ := by
      rw [show (2 : ℝ≥0∞) ^ num(level + 8) = 2 ^ 8 * 2 ^ num(level) by rw [← pow_add],
        ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp),
        one_mul]
    rw [sq, mul_assoc, ← mul_assoc _ (_ / _), e]
    grw [hl', ← this, c (q + qE) T (by omega)]
    calc _ = ((2 ^ 8 * (qE + 1) : ℕ) : ℝ≥0∞) * (T * (2 ^ num(level + 8))⁻¹) := by push_cast; ring
      _ ≤ T * (T * (2 ^ num(level + 8))⁻¹) := by gcongr; omega
      _ = _ := by ring
  have i (a b : ℕ) (h : b ≤ a) : ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ (2 ^ b)⁻¹ :=
    ENNReal.inv_le_inv.2 (by gcongr; norm_num)
  have t4 : (T : ℝ≥0∞) ^ 2 ≤ T ^ 3 := by gcongr; norm_num
  refine le_sq_of_rt_le ((rt_add_le ..).trans ?_)
  rw [rt_of_sq, QPrf.searchErr, add_assoc, add_assoc (rt p)]
  refine add_le_add le_rfl ?_
  grw [rt_add_le, rt_add_le, mul_add, mul_add, mul_assoc 2 ((qE + 1 : ℕ) : ℝ≥0∞) (rt (_ * _)), r1, r2,
    k, z, o, c (q + qE + 1) T (by omega), c (qE + 1) T (by omega), i num(level / 2 + 4) num(level / 2 + 1) (by norm_num),
    i num(fpBits / 2 - 5) num(fpBits / 2 - 12) (by norm_num), i num(fpBits / 2 - 7) num(fpBits / 2 - 12) (by norm_num), div_eq_mul_inv, div_eq_mul_inv,
    ← two_pow_inv_le (a := num(fpBits / 2 - 12)) (b := num(fpBits / 2 - 15)) 6 3 (by norm_num) rfl]
  have e : (2 : ℝ≥0∞) * (2 ^ num(level / 2 + 1))⁻¹ = (2 ^ num(level / 2))⁻¹ := by
    rw [pow_succ' 2 num(level / 2), ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  calc _ = 2 * (T : ℝ≥0∞) * (2 ^ num(level / 2))⁻¹ + T * (2 * (2 ^ num(level / 2 + 1))⁻¹) + (4 * T ^ 3 + 2 * T ^ 2) * (2 ^ num(fpBits / 2 - 12))⁻¹ := by ring
    _ ≤ 2 * T * (2 ^ num(level / 2))⁻¹ + T * (2 ^ num(level / 2))⁻¹ + (4 * T ^ 3 + 2 * T ^ 3) * (2 ^ num(fpBits / 2 - 12))⁻¹ := by
      rw [e]; gcongr
    _ = _ := by ring

end Sylvanite
