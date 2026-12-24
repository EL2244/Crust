import LargeRobust.Statement.Blame
import MoulinCores.Proof.Join.Figures

/-! # Four terms of Theorem 6 of proofs/tables-large-robust.md at their counts -/
namespace LargeRobust.Witness
open Common
open MoulinCores (bits)
open MoulinCores.Join

/-- **The terms for one release and one call, times their counts.** Over 2^64 long releases or steps (E4) the term 2^N/q^12 gives under 2^-111 among 100 holders, and
2^-12 to 2^-11 among 200. At 2^128 calls the term 2/q^6 gives 2^-9 to 2^-8. Over 2^64 refusals the term 2^-128 gives 2^-64.
The term 2^-127 for tags reaches 1 at 2^127 calls. -/
theorem totals : (2 : ℝ) ^ 64 * (2 ^ 100 / q ^ 12) < bits 111 ∧ (bits 12 < (2 : ℝ) ^ 64 * (2 ^ 200 / q ^ 12) ∧ (2 : ℝ) ^ 64 * (2 ^ 200 / q ^ 12) < bits 11) ∧
    (bits 9 < (2 : ℝ) ^ 128 * (2 / q ^ 6) ∧ (2 : ℝ) ^ 128 * (2 / q ^ 6) < bits 8) ∧ (2 : ℝ) ^ 64 * bits 128 = bits 64 ∧
    (2 : ℝ) ^ 127 * bits 127 = 1 := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by rw [bits_ofNat, bits_ofNat]; norm_num, ?_⟩ <;> rw [bits_ofNat] <;> norm_num [q]

end LargeRobust.Witness
