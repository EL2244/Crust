import MoulinMajority.Adaptive.OnBytes.Counted.KemNumbers
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.TopRows
/-! # The rows of the table of numbers for the solver against ML-KEM -/
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Counted.Kem.Numbers
open MoulinMajority.Adaptive.OnBytes.Counted.Numbers (bill_le spent_le steps_le)

theorem rows : Rows := by
  refine ⟨fun G k x y η h n w m hm a q ℓ l => ?_, fun x y h => ?_, fun y g => ⟨fun ℓ l => (steps_le g c 1 (m := 1087) (by omega)).trans (by decide +kernel),
    fun j hj ℓ l => (steps_le g c j l).trans (by revert j; decide +kernel), fun ℓ l => (steps_le g c 5 l).trans (by decide +kernel)⟩, by decide +kernel,
    by norm_num [reading]⟩
  · have := spent_le (T := 111 * 2 ^ (m + 52)) (U := 47 * 2 ^ (m + 34)) h.free h.2.1 n w a c η (by clear a; revert m; decide +kernel)
    have := Nat.mul_le_mul_left q ((steps_le h.2.2.2 c 5 l).trans (show _ ≤ 81 * 2 ^ 18 by decide +kernel))
    have := Nat.mul_le_mul_right y.ζ (show (x.M + 1) * c 34 + G.n * c 35 ≤ 8197 * 2 ^ m from
      le_trans (b := (2 ^ m + 1) * c 34 + 2 ^ 32 * c 35) (by gcongr) (by clear * - hm; revert m; decide +kernel))
    simp only [show c 32 = 0 from rfl, show c 33 = 0 from rfl] at *; unfold spent; omega
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> exact (bill_le h.free h.1 h.2.1 ..).trans (by decide +kernel)
end MoulinMajority.Adaptive.OnBytes.Counted.Kem.Numbers
