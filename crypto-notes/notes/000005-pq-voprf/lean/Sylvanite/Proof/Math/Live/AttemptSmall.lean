import Sylvanite.Proof.Math.Oracle.Basic
import Meta.Num
/-! The small terms of the provers' restart bounds add up to at most `10^-6`. -/
open ENNReal
namespace Sylvanite.Live

theorem mul_inv_pow_le {n a b : ℕ} (h : n * 2 ^ b ≤ 2 ^ a) :
    (n : ℝ≥0∞) * (2 ^ a)⁻¹ ≤ (2 ^ b)⁻¹ := by
  rw [← div_eq_mul_inv, ENNReal.div_le_iff (by simp) (by simp), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
  exact_mod_cast h

theorem grind_small {g : ℕ} (hg : g ≤ 24) :
    (1 - ((2 : ℝ≥0∞) ^ g)⁻¹) ^ 2 ^ 32 ≤ (2 ^ 100)⁻¹ := by
  have h1 : (1 - ((2 : ℝ) ^ g)⁻¹) ^ 2 ^ g ≤ 2⁻¹ := by
    have h0 : ((2 : ℝ) ^ g)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    calc _ ≤ Real.exp (-((2 : ℝ) ^ g)⁻¹) ^ 2 ^ g := by
          gcongr
          linarith [Real.add_one_le_exp (-((2 : ℝ) ^ g)⁻¹)]
      _ = (Real.exp 1)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; field_simp
      _ ≤ 2⁻¹ := by gcongr; linarith [Real.add_one_le_exp 1]
  have h2 : (1 - ((2 : ℝ≥0∞) ^ g)⁻¹) ^ 2 ^ g ≤ 2⁻¹ := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.2 (one_le_pow₀ one_le_two)) one_ne_top]
    simpa using h1
  have e : 2 ^ 32 = 2 ^ g * 2 ^ (32 - g) := by rw [← pow_add]; congr 1; omega
  rw [e, pow_mul, ENNReal.inv_pow (n := 100)]
  refine (pow_le_pow_left' h2 _).trans (pow_le_pow_right_of_le_one' (by simp) ?_)
  exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 8 ≤ 32 - g by omega))

theorem pos_small {l logN : ℕ} (h : 2 * l ≤ 2 ^ logN) (hN : logN ≤ 64) :
    (l : ℝ≥0∞) * ((l : ℝ≥0∞) / 2 ^ logN) ^ 256 ≤ (2 ^ 100)⁻¹ := by
  have h1 : (l : ℝ≥0∞) / 2 ^ logN ≤ 2⁻¹ := by
    simpa [div_eq_mul_inv] using mul_inv_pow_le (n := l) (a := logN) (b := 1) (by omega)
  have := Nat.pow_le_pow_right two_pos hN
  calc _ ≤ (l : ℝ≥0∞) * (2 ^ 256)⁻¹ := by rw [ENNReal.inv_pow]; gcongr
    _ ≤ _ := mul_inv_pow_le (by omega)

theorem table_small {T : ℕ} (hT : T ≤ 2 ^ num(digestBits - 24)) {a b : ℝ≥0∞} (ha : a ≤ (2 ^ num(digestBits))⁻¹)
    (hb : b ≤ (2 ^ num(digestBits))⁻¹) : (T + 1 : ℕ) * (a + b) ≤ (2 ^ 22)⁻¹ :=
  calc _ ≤ (T + 1 : ℕ) * ((2 ^ num(digestBits))⁻¹ + (2 ^ num(digestBits))⁻¹ : ℝ≥0∞) := by gcongr
    _ = ((T + 1) * 2 : ℕ) * (2 ^ num(digestBits))⁻¹ := by push_cast; ring
    _ ≤ _ := mul_inv_pow_le (by omega)

theorem small_sum : (8 * (2 ^ 100)⁻¹ + (2 ^ 22)⁻¹ : ℝ≥0∞) ≤ 1 / 10 ^ 6 := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end Sylvanite.Live
