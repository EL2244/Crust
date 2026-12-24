import MoulinHelped.Adaptive.Counted.Numbers
import MoulinHelped.Adaptive.Counted.Witness.Spec
/-! # The control on the count, at the proved numbers -/
namespace MoulinHelped.Adaptive.Counted.Witness
open Numbers
/-- From 2^62 committees on, the numbers allow fewer than m² steps on the adversary sweep, at the example prices, with strings of at most 2^24
bits and with κ and ζ up to 2^64. So by WalkFails no reduction that walks fits them from 2^62 to 2^89 committees, for a cap on strings from
2^16 to 2^24 bits. -/
def WalkRow : Prop := ∀ m ≥ 2 ^ 62, ∀ x y, x.M = 2 * m → Priced x y → y.κ ≤ 2 ^ 64 → y.ζ ≤ 2 ^ 64 → ∀ i < 4, spent x y (c i) (trios m) < m ^ 2
theorem walk_row : WalkRow := fun m hm x y e ⟨hB, hσ, hγ, hg⟩ hκ hζ i hi => by
  let top (j : ℕ) := c i j + c i (j + 1) * (2 ^ 24 + 2 ^ 20 + 2 ^ 24) + 2 ^ 18 * (c i (j + 2) + c i (j + 3) * (2 ^ 24 / 1088 + 1))
  have le (j) : bill x y (c i) j ≤ top j := by unfold bill; dsimp only [top]; gcongr
  have num : top 8 ≤ 2 ^ 79 ∧ top 16 ≤ 2 ^ 54 ∧ top 24 ≤ 2 ^ 57 ∧ top 40 ≤ 2 ^ 61 ∧ c i 32 ≤ 2 ^ 56 ∧ c i 33 ≤ 2 ^ 56 := by
    clear le; revert i; decide +kernel
  calc spent x y (c i) (trios m) ≤ 2 ^ 79 + (2 * m + 1) * 2 ^ 54 + m * 2 ^ 57 + m * 2 ^ 61 + 2 ^ 56 * 2 ^ 64 + 2 ^ 56 * 2 ^ 64 := by
        unfold spent; rw [e]
        gcongr
        exacts [(le _).trans num.1, (le _).trans num.2.1, min_le_right .., (le _).trans num.2.2.1, min_le_right .., (le _).trans num.2.2.2.1,
          num.2.2.2.2.1, num.2.2.2.2.2]
    _ < m ^ 2 := by nlinarith
end MoulinHelped.Adaptive.Counted.Witness
