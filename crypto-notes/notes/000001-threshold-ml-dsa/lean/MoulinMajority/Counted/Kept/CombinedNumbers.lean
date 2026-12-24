import MoulinMajority.Counted.CombinedNumbers
import MoulinMajority.Counted.Kept.Combined
import MoulinMajority.Counted.Kept.ForgeryNumbers
/-! # Kept states: the numbers of the costs for the combined claim -/
open MoulinMajority.Counted.Combined.Numbers MoulinMajority.Counted.Kept.Numbers
namespace MoulinMajority.Counted.Kept.Combined.Numbers
open MoulinMajority.Counted (Caps)

def c (i j : ℕ) : ℕ := if j < 128 then Counted.Combined.Numbers.c i j else kept i j
/-- The rows of CombinedNumbers, the upkeep with the copies by digests, and the ratios. -/
def Rows : Prop := Counted.Combined.Numbers.Rows ∧
  (∀ x : Caps, ∀ m ∈ [64, 72, 73], x.M ≤ 2 ^ m → ∀ r ∈ [(13, 56), (18, 60)], ∀ g ≤ 2 ^ r.1, ∀ i ∈ [0, 1, 2],
    (g / 1088 + 6) * Forgery.upkeep x (c i) < 2 ^ (m + r.2)) ∧ Ratios c
def Claims : Prop := Combined.Claims c ∧ Rows
end MoulinMajority.Counted.Kept.Combined.Numbers
