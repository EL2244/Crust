import MoulinMajority.Proof.Selection.Skew
import MoulinMajority.Proof.Selection.Small
noncomputable section
namespace MoulinMajority
open Classical Finset

theorem countLarge : CountLarge := by
  intro G ρ L K n p hG hne hLK hKon hL hK hk hlife
  unfold maxFailures; simp only []
  rw [if_neg (by omega)]
  by_cases h2 : 2 * #K ≤ #(G.members ρ) - G.threshold ρ
  · rw [if_pos h2]; exact Bound.countMid G ρ L K n p hG hne hLK hKon hL hK h2 hlife
  · rw [if_neg h2]; exact Bound.countSkew G ρ L K n p hG hne hLK hKon hL hK hk (by omega) hlife
theorem bounded : SelectionBound := bounded_of wideNames countSmall countLarge
end MoulinMajority
