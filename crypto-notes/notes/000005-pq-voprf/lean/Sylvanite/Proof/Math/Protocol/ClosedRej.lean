import Sylvanite.Proof.Math.Protocol.Closed
import Sylvanite.Proof.Math.Protocol.Client.Rejects
/-! Closed forms in which the check slots' error is paid per rejection. `R = qF` is always
allowed (`Comp.Budget.of_cost`). -/
open ENNReal
namespace Sylvanite.Suite

theorem rejErr_le {S : Suite} {ε : ℝ≥0∞} {R n T : ℕ}
    (hD : (Fintype.card S.H.Dig : ℝ≥0∞) = 2 ^ num(digestBits)) (hR : R ≤ T) (hT : n ≤ T) :
    S.rejErr ε R n ≤ R * ε + 2 * T ^ 2 / 2 ^ num(digestBits) := by
  have h1 : (R : ℝ≥0∞) ≤ T ^ 2 := le_trans (by exact_mod_cast hR) (nat_le_sq T)
  simp only [rejErr, hD]
  calc _ = R * ε + (R * (2 ^ num(digestBits))⁻¹ + (n : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits)) := by ring
    _ ≤ R * ε + (T ^ 2 * (2 ^ num(digestBits))⁻¹ + T ^ 2 / 2 ^ num(digestBits)) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ring

end Sylvanite.Suite
