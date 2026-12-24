import Glaze.Finer.Game.Statement.Key
-- A copy of `Glaze.Game.Statement.KeyWeights` for cells of 11 bits and more signers.
/-! # Glaze: the weights of a rest

A party predicts a part of its share from the estimates of its groups, with one weight for each size of a group and number of signers
in it. The weights here are integers over an odd unit `Q`, near the least-squares weights of the specification, which are integers over
`2³⁰`. Single weights differ from these by up to 34%, and at 5 of 7 by under 5%. The variance of a rest is at most 0.02% above the least at 13 of 19
and 17 of 25. At 5 of 7 it is at most 0.19% above the least before the rounding, and 0.4% after it (computed). No weight reads `u₀`. -/
noncomputable section
namespace Glaze.Game
open Common Finset Classical

/-- For each `(T, N, T')`: the unit `Q`, and `Q D` times the weights, by the size of the group and then by the number of signers in it, both
from 1 on. -/
def weights : List ((ℕ × ℕ × ℕ) × ℕ × List (List ℤ)) := [
  ((17, 25, 18), 3245, [[413974], [166174, 48893], [21710, 3019, 2018], [17958, 1921, 344, 599], [11858, 1079, 110, 43, 135], [15955, 1279, 76, 15, 11, 55], [31371, 2274, 82, 10, 3, 4, 27], [110270, 7357, 147, 12, 2, 1, 2, 17]]),
  ((13, 19, 13), 351, [[10448], [5336, 1334], [1093, 88, 100], [1184, 52, 15, 40], [1413, 39, 6, 3, 16], [3647, 55, 5, 1, 1, 10]]),
  ((17, 25, 25), 935, [[85947], [0, 17252], [0, 0, 820], [0, 0, 0, 210], [0, 0, 0, 0, 34], [0, 0, 0, 0, 0, 11], [0, 0, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 0, 1]]),
  ((13, 19, 19), 403, [[8180], [0, 2088], [0, 0, 156], [0, 0, 0, 46], [0, 0, 0, 0, 12], [0, 0, 0, 0, 0, 5]]),
  ((5, 7, 5), 45, [[54], [62, 15]]),
  ((5, 7, 6), 45, [[43], [54, 21]]),
  ((5, 7, 7), 25, [[20], [0, 13]])]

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
