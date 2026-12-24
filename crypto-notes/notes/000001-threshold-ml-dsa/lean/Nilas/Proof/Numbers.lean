import Nilas.Proof.Plan
import Common.OracleGames.Proof.Chains
import Common.Tools.Calls
/-! # Small facts on numbers for the top of the proof -/
noncomputable section
namespace Nilas.Plan
open Common ShortLived Classical Finset Function

theorem chance_nonneg (S : Signer) (𝒜 : ShortLived.Adversary S) : 0 ≤ ShortLived.chance S 𝒜 := ENNReal.toReal_nonneg

/-- The square of a root step grows with what stands under the root. -/
theorem root_mono {y y' x : ℝ} (h : y ≤ y') (h0 : 0 ≤ √y + x) : (√y + x) ^ 2 ≤ (√y' + x) ^ 2 :=
  pow_le_pow_left₀ h0 (by linarith [Real.sqrt_le_sqrt h]) 2

theorem pair_nonneg (N : ℕ) : (0 : ℝ) ≤ (N : ℝ) * (N - 1) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ N := by exact_mod_cast h
    nlinarith

end Nilas.Plan
