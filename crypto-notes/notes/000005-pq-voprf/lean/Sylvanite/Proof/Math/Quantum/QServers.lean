import Sylvanite.Spec.Math.Quantum.QServers
import Sylvanite.Proof.Math.Quantum.QClients
import Sylvanite.Proof.Math.Quantum.OneSuites
import Sylvanite.Proof.Math.Quantum.KdfSuites
import Sylvanite.Proof.Math.Final.Guess
import Sylvanite.Proof.Math.Final.SecureLeak
/-! Arithmetic for unforgeability with many keys. -/
open ENNReal
namespace Sylvanite.Final
open Bridge Scheme Model Suites Quantum

theorem sq_add_le (y w z : ℝ≥0∞) : (rt y + z) ^ 2 + w ≤ (rt (y + w) + z) ^ 2 :=
  calc _ = y + w + 2 * rt y * z + z ^ 2 := by rw [add_sq, rt_sq]; ring
    _ ≤ y + w + 2 * rt (y + w) * z + z ^ 2 := by gcongr; exact rt_mono le_self_add
    _ = _ := by rw [add_sq, rt_sq]

theorem slack_le {K g h T : ℕ} (hK : K ≤ 2 ^ 19) (hT : 2 ^ 10 ≤ T) (a : ℝ≥0∞) {z : ℕ}
    (hz : num(level - 8) ≤ z) :
    K * a + (K * (g * h ^ 2 + 1) + 34 * h ^ 2) / 2 ^ num(level) + T ^ 3 / 2 ^ num(digestBits - 13) + T / 2 ^ num(digestBits - 18) + 1 / 2 ^ z
      + 5 * (T / 2 ^ num(digestBits / 2 - 11)) + 16 * T / 2 ^ num(digestBits / 2)
      ≤ K * a + (K * g + 34 : ℕ) * h ^ 2 / 2 ^ num(level) + T / 2 ^ num(level - 15) + T ^ 3 / 2 ^ num(digestBits - 13) := by
  have h1 : (T : ℝ≥0∞) / 2 ^ num(digestBits - 18) ≤ T / 2 ^ num(level) := by gcongr <;> norm_num
  have h2 : (1 : ℝ≥0∞) / 2 ^ z ≤ 1 / 2 ^ num(level - 8) := by gcongr; norm_num
  have h4 (a b : ℕ) (h : a ≤ b) : (T : ℝ≥0∞) / 2 ^ b ≤ T / 2 ^ a := by gcongr; norm_num
  have h3 : ((K + 17 * T + 2 ^ 8 + 5 * 2 ^ 11 * T : ℕ) : ℝ≥0∞) ≤ (2 ^ 15 * T : ℕ) := by
    exact_mod_cast (by omega : K + 17 * T + 2 ^ 8 + 5 * 2 ^ 11 * T ≤ 2 ^ 15 * T)
  have e (a b : ℕ) (h : a + b = num(level)) : ((2 : ℝ≥0∞) ^ a)⁻¹ = 2 ^ b * (2 ^ num(level))⁻¹ := by
    rw [← h, pow_add, ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
      ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
  grw [h1, h2, h4 num(level - 11) num(digestBits / 2 - 11) (by norm_num), mul_div_assoc 16,
    h4 num(level) num(digestBits / 2) (by norm_num)]
  simp only [div_eq_mul_inv, e num(level - 11) 11 rfl, e num(level - 8) 8 rfl, e num(level - 15) 15 rfl]
  calc _ = K * a + ((K * g + 34) * h ^ 2 + (K + 17 * T + 2 ^ 8 + 5 * 2 ^ 11 * T : ℕ)) *
        ((2 : ℝ≥0∞) ^ num(level))⁻¹ + T ^ 3 * (2 ^ num(digestBits - 13))⁻¹ := by push_cast; ring
    _ ≤ K * a + ((K * g + 34) * h ^ 2 + (2 ^ 15 * T : ℕ)) * ((2 : ℝ≥0∞) ^ num(level))⁻¹
        + T ^ 3 * (2 ^ num(digestBits - 13))⁻¹ := by gcongr
    _ = _ := by push_cast; ring

end Sylvanite.Final
