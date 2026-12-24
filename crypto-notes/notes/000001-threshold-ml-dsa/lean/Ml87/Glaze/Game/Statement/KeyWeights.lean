import Ml87.Glaze.Game.Statement.Key
-- A copy of `Glaze.Game.Statement.KeyWeights` at the constants of ML-DSA-87.
/-! # Glaze: the weights of a rest at `T < N`

A party predicts a part of its share from the estimates of its groups, with one weight for each size of a group and number of signers
in it. The weights here are integers over an odd unit `Q`, near the least-squares weights of the specification, which are integers over
`2³⁰`. The smallest weights round to 0 or 1, and at 5 of 7 all lie within 5% of these. The variance of a rest is at most 0.005% above the least at 13 of 19
and 17 of 25. At 5 of 7 it is at most 0.5% above the least before the rounding, and 1.3% after it (computed). Both widths of the key take the same
weights. No weight reads `u₀`, and at `T = N` there is no weight. -/
noncomputable section
namespace Glaze.Game
open Common Finset Classical

/-- For each `(T, N, T')`: the unit `Q`, and `Q D` times the weights, by the size of the group and then by the number of signers in it, both
from 1 on. -/
def weights : List ((ℕ × ℕ × ℕ) × ℕ × List (List ℤ)) := [
  ((17, 25, 17), 345, [[46613], [18715, 4679], [2443, 210, 230], [2020, 103, 30, 75], [1334, 45, 7, 4, 19], [1798, 41, 4, 1, 1, 8], [3531, 52, 4, 1, 0, 0, 4], [12412, 103, 5, 1, 0, 0, 0, 3]]),
  ((13, 19, 13), 143, [[4264], [2177, 543], [440, 36, 40], [483, 22, 6, 17], [577, 16, 2, 1, 6], [1489, 23, 2, 0, 0, 4]]),
  ((17, 25, 25), 529, [[48626], [0, 9760], [0, 0, 460], [0, 0, 0, 119], [0, 0, 0, 0, 21], [0, 0, 0, 0, 0, 6], [0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 1]]),
  ((13, 19, 19), 495, [[10093], [0, 2578], [0, 0, 185], [0, 0, 0, 55], [0, 0, 0, 0, 15], [0, 0, 0, 0, 0, 6]]),
  ((5, 7, 5), 27, [[32], [37, 9]]),
  ((5, 7, 6), 9, [[9], [11, 4]]),
  ((5, 7, 7), 25, [[21], [0, 12]])]

namespace Row
variable (ρ : Row)
/-- The unit of the row. -/
def Q : ℕ := ((weights.lookup (ρ.T, ρ.N, ρ.T')).getD (1, [])).1
/-- The weight of a group of `g` parties with `a` signers, and 0 outside the table. -/
def weight (g a : ℕ) : ℤ := (((weights.lookup (ρ.T, ρ.N, ρ.T')).getD (1, [])).2.getD (g - 1) []).getD (a - 1) 0
/-- `D` times the predicted part of the share of `i` in `S`: the weighted sum of its estimates, rounded coefficient by coefficient. -/
def cut (S : Finset (Party ρ)) (i : Party ρ) (estimate : Finset (Party ρ) → Pair) : Pair :=
  let y := ∑ G with i ∈ G, ρ.weight #G #(G ∩ S) • estimate G
  (fun k => round ((y.1 k : ℚ) / ρ.Q), fun k => round ((y.2 k : ℚ) / ρ.Q))
end Row

end Glaze.Game
