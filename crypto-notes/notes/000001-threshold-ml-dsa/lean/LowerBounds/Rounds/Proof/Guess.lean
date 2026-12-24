import LowerBounds.Rounds.Statement.Guess
import LowerBounds.Rounds.Proof.Omitted
/-! The sum of the guesses, and its value at level 192. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

theorem guess_sum_proof : GuessSum := by
  intro q Q lam ε h
  have h2 : (0 : ℝ) < 2 ^ lam := by positivity
  calc ∑ t ∈ range (q + 1), ε t ≤ ∑ _t ∈ range (q + 1), (Q : ℝ) / 2 ^ lam :=
        sum_le_sum fun t ht => (le_div_iff₀ h2).2 (h t (Nat.lt_succ_iff.1 (mem_range.1 ht)))
    _ = (q + 1) * Q / 2 ^ lam := by simp [mul_div_assoc]

theorem omitted_level_proof : OmittedLevel := by
  intro L W Y C Z _ _ _ F hon P q Q lam hq hε
  exact (omitted_query_proof L W Y C Z F hon P q hq).trans (guess_sum_proof q Q lam _ hε)

theorem guess90_proof : Guess90 := by
  intro q Q hq hQ
  have a : ((q : ℝ) + 1) * Q ≤ (2 ^ 90 + 1) * 2 ^ 90 := by
    gcongr
    · exact_mod_cast hq
    · exact_mod_cast hQ
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show ((2 : ℝ) ^ 90 + 1) * 2 ^ 90 * 2 ^ 11 < 1 * 2 ^ 192 by norm_num]

end LowerBounds.Rounds
