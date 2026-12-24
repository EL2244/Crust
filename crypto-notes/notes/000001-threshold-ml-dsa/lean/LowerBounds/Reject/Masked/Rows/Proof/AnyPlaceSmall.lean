import LowerBounds.Reject.Masked.Rows.Proof.AnyPlaceChain
/-! # Chains at 3 of 5 and 7 of 10, with test vectors in units of `10^-7` -/
namespace LowerBounds.Reject.Masked.Rows
open Finset

namespace Place

/-- Single places, then 2 and 1. -/
def three : Plan 3 2 1 where
  blks := [[0, 1, 2], [0, 0, 1]]
  sizes := [[1, 1, 1], [2, 1]]
  pars := [[0, 0, 1], [0, 0]]
  den := 2
  tests :=
    [[[[6049504, -6049504, 0]],
      [[-6049504, 6049504, 0]],
      [[0, 0, 0]]],
     [[[3469813, 3469813, -1799063],
       [3072664, 3072664, 659867]],
      [[-1139195, -1139195, 10609298]]]]

theorem three_good : three.Good := by decide +kernel

theorem three_sums : three.linear = 71586520 ∧ three.padded = 625257634652428 ∧ three.crowd ≤ 700 := by decide +kernel

theorem three_weight : ∑ c ∈ range (2 * (2 + 1) + 1), |three.weight c| ≤ 354806321253751 := by decide +kernel

/-- Single places, then 2, 2 and 3, then 4 and 3, then 7. -/
def seven : Plan 7 3 3 where
  blks := [[0, 1, 2, 3, 4, 5, 6], [0, 0, 1, 1, 2, 2, 2], [0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0]]
  sizes := [[1, 1, 1, 1, 1, 1, 1], [2, 2, 3], [4, 3], [7]]
  pars := [[0, 0, 1, 1, 2, 2, 2], [0, 0, 1], [0, 0], [0]]
  den := 84
  tests :=
    [[[[7029974, -7029974, 0, 0, 0, 0, 0]],
      [[-7029974, 7029974, 0, 0, 0, 0, 0]],
      [[0, 0, 7029974, -7029974, 0, 0, 0]],
      [[0, 0, -7029974, 7029974, 0, 0, 0]],
      [[0, 0, 0, 0, 9373299, -4686649, -4686649]],
      [[0, 0, 0, 0, -4686649, 9373299, -4686649]],
      [[0, 0, 0, 0, -4686649, -4686649, 9373299]]],
     [[[2734656, 2734656, -2734656, -2734656, 0, 0, 0],
       [1146948, 1146948, -1146948, -1146948, 0, 0, 0]],
      [[-2734656, -2734656, 2734656, 2734656, 0, 0, 0],
       [-1146948, -1146948, 1146948, 1146948, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0]]],
     [[[968691, 968691, 968691, 968691, -1291588, -1291588, -1291588],
       [221725, 221725, 221725, 221725, -295633, -295633, -295633],
       [83538, 83538, 83538, 83538, -111385, -111385, -111385],
       [166411, 166411, 166411, 166411, -221881, -221881, -221881]],
      [[-1350841, -1350841, -1350841, -1350841, 1801122, 1801122, 1801122],
       [-420852, -420852, -420852, -420852, 561136, 561136, 561136],
       [-226567, -226567, -226567, -226567, 302090, 302090, 302090]]],
     [[[61139, 61139, 61139, 61139, 61139, 61139, 61139],
       [58245, 58245, 58245, 58245, 58245, 58245, 58245],
       [58173, 58173, 58173, 58173, 58173, 58173, 58173],
       [59379, 59379, 59379, 59379, 59379, 59379, 59379]]]]

theorem seven_good : seven.Good := by decide +kernel

theorem seven_sums : seven.linear = 8966032632 ∧ seven.padded = 1732112891472418 ∧ seven.crowd ≤ 10100 := by decide +kernel

theorem seven_weight : ∑ c ∈ range (2 * (3 + 1) + 1), |seven.weight c| ≤ 1058726606847187 := by decide +kernel

/-- The same chain, with test vectors for the best sharing. -/
def best : Plan 7 3 3 where
  blks := [[0, 1, 2, 3, 4, 5, 6], [0, 0, 1, 1, 2, 2, 2], [0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0]]
  sizes := [[1, 1, 1, 1, 1, 1, 1], [2, 2, 3], [4, 3], [7]]
  pars := [[0, 0, 1, 1, 2, 2, 2], [0, 0, 1], [0, 0], [0]]
  den := 84
  tests :=
    [[[[8261124, -8261124, 0, 0, 0, 0, 0]],
      [[-8261124, 8261124, 0, 0, 0, 0, 0]],
      [[0, 0, 8261124, -8261124, 0, 0, 0]],
      [[0, 0, -8261124, 8261124, 0, 0, 0]],
      [[0, 0, 0, 0, 11014832, -5507416, -5507416]],
      [[0, 0, 0, 0, -5507416, 11014832, -5507416]],
      [[0, 0, 0, 0, -5507416, -5507416, 11014832]]],
     [[[3622871, 3622871, -3622871, -3622871, 0, 0, 0],
       [412304, 412304, -412304, -412304, 0, 0, 0]],
      [[-3622871, -3622871, 3622871, 3622871, 0, 0, 0],
       [-412304, -412304, 412304, 412304, 0, 0, 0]],
      [[0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0]]],
     [[[1467051, 1467051, 1467051, 1467051, -1956068, -1956068, -1956068],
       [68178, 68178, 68178, 68178, -90904, -90904, -90904],
       [29074, 29074, 29074, 29074, -38765, -38765, -38765],
       [23204, 23204, 23204, 23204, -30939, -30939, -30939]],
      [[-1965612, -1965612, -1965612, -1965612, 2620815, 2620815, 2620815],
       [-133852, -133852, -133852, -133852, 178470, 178470, 178470],
       [-68212, -68212, -68212, -68212, 90949, 90949, 90949]]],
     [[[64465, 64465, 64465, 64465, 64465, 64465, 64465],
       [61109, 61109, 61109, 61109, 61109, 61109, 61109],
       [61110, 61110, 61110, 61110, 61110, 61110, 61110],
       [62261, 62261, 62261, 62261, 62261, 62261, 62261]]]]

theorem best_good : best.Good := by decide +kernel

theorem best_sums : best.linear = 9505450632 ∧ best.padded = 1626284456959394 ∧ best.crowd ≤ 10100 := by decide +kernel

theorem best_weight : ∀ c ∈ range 9, best.weight c =
    ([74936640245400, 362352063277288, 257537789257200, -1032904474543774, 1502614402478672] : List ℤ).getD c 0 := by decide +kernel

end Place
open Place

theorem placed_three : Placed 3 5 1 700 1.19 :=
  Plan.placed three_good (by norm_num) (K := 10 ^ 7) (Q := 354806321253751) (by norm_num) (by exact_mod_cast three_sums.2.2)
    (by exact_mod_cast three_weight) (by rw [three_sums.1, three_sums.2.1, show three.den = 2 from rfl]; norm_num)

theorem placed_seven : Placed 7 10 3 10100 1.52 :=
  Plan.placed seven_good (by norm_num) (K := 10 ^ 7) (Q := 1058726606847187) (by norm_num) (by exact_mod_cast seven_sums.2.2)
    (by exact_mod_cast seven_weight) (by rw [seven_sums.1, seven_sums.2.1, show seven.den = 84 from rfl]; norm_num)

theorem placedSeven_of (h : GramSeven) : PlacedSeven := by
  intro M a ψ hψ hB S
  obtain ⟨γ, hγ, g6, g5, g4, g3, g2⟩ := h M ψ hB
  refine Plan.carries_all best_good (by norm_num) hψ hγ S (K := 10 ^ 7) (Q := 1125 * 10 ^ 12) (by norm_num)
    (by exact_mod_cast best_sums.2.2) ?_ (by rw [best_sums.1, best_sums.2.1, show best.den = 84 from rfl]; norm_num)
  rw [sum_congr rfl fun c hc => by rw [best_weight c hc]]
  rw [abs_le] at g5 g4 g3 g2
  simp only [sum_range_succ, range_zero, sum_empty]
  norm_num [g6]
  linarith [g5.1, g4.2, g3.2, g2.2]

end LowerBounds.Reject.Masked.Rows
