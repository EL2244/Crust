import Glaze.Game.Statement.Key

/-! # Glaze: the weights of a rest at `T < N`

A party predicts a part of its share from the estimates of its groups, with one weight for each size of a group and number of signers
in it. The weights here are integers over an odd unit `Q`, near the least-squares weights of the specification, which are integers over
`2³⁰`. Single weights differ from these by up to 39%. The variance of a rest is at most 0.05% above the least before the rounding, and 0.11% after
it (computed). No weight reads `u₀`, and at `T = N` there is no weight. -/
noncomputable section
namespace Glaze.Game
open Common Finset Classical

/-- For each `(T, N)`: the unit `Q`, and `Q D` times the weights, by the size of the group and then by the number of signers in it, both
from 1 on. -/
def weights : List ((ℕ × ℕ) × ℕ × List (List ℤ)) := [
  ((5, 7), 45, [[54], [62, 15]]),
  ((6, 9), 539, [[441], [961, 306], [455, 33, 61]]),
  ((7, 10), 343, [[562], [490, 123], [325, 21, 26]]),
  ((8, 12), 195, [[762], [1016, 301], [297, 26, 37], [661, 24, 7, 31]]),
  ((9, 13), 169, [[1057], [747, 186], [296, 21, 26], [549, 19, 5, 15]]),
  ((11, 15), 121, [[1019], [451, 86], [233, 14, 11], [381, 11, 2, 5]]),
  ((13, 19), 319, [[9505], [4851, 1213], [993, 77, 91], [1075, 49, 14, 36], [1284, 35, 5, 3, 14], [3315, 50, 4, 1, 1, 9]]),
  ((14, 20), 567, [[19842], [7903, 1791], [1932, 145, 145], [1848, 79, 20, 47], [2305, 59, 8, 4, 17], [5869, 82, 7, 2, 2, 9]])]

namespace Row
variable (ρ : Row)
/-- The unit of the row. -/
def Q : ℕ := ((weights.lookup (ρ.T, ρ.N)).getD (1, [])).1
/-- The weight of a group of `g` parties with `a` signers, and 0 outside the table. -/
def weight (g a : ℕ) : ℤ := (((weights.lookup (ρ.T, ρ.N)).getD (1, [])).2.getD (g - 1) []).getD (a - 1) 0
/-- `D` times the predicted part of the share of `i` in `S`: the weighted sum of its estimates, rounded coefficient by coefficient. -/
def cut (S : Finset (Party ρ)) (i : Party ρ) (estimate : Finset (Party ρ) → Pair) : Pair :=
  let y := ∑ G with i ∈ G, ρ.weight #G #(G ∩ S) • estimate G
  (fun k => round ((y.1 k : ℚ) / ρ.Q), fun k => round ((y.2 k : ℚ) / ρ.Q))
end Row

end Glaze.Game
