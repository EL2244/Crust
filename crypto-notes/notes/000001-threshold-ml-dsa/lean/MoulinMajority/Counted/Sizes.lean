import MoulinMajority.Counted.CombinedNumbers
/-! # Two facts on the numbers that the rows at 2^64 messages and more do not show -/
namespace MoulinMajority.Counted
/-- The calls of the games on ML-KEM that the count allows the reduction with the numbers c, at 2^40 parties and M messages. -/
def kemCalls (c : ℕ → ℕ) (M : ℕ) : ℕ := c 13 + 2 ^ 40 * c 21 + (M + 1) * c 37
/-- The lattice reductions have a fixed part of 2^96 to 2^97 steps, for tables of dithers. The calls of ML-KEM's game stay under
2^64 up to the first count of messages, and pass it at twice that count. -/
def Sizes : Prop := (∀ i ∈ [1, 2], 2 ^ 96 < Combined.Numbers.c i 8 ∧ Combined.Numbers.c i 8 < 2 ^ 97 ∧ Forgery.Numbers.c i 8 = Combined.Numbers.c i 8) ∧
  (kemCalls (Forgery.Numbers.c 0) (2 ^ 52) < 2 ^ 64 ∧ 2 ^ 64 < kemCalls (Forgery.Numbers.c 0) (2 ^ 53)) ∧
  kemCalls (Combined.Numbers.c 0) (2 ^ 45) < 2 ^ 64 ∧ 2 ^ 64 < kemCalls (Combined.Numbers.c 0) (2 ^ 46)
theorem sizes : Sizes := by unfold Sizes; decide +kernel
end MoulinMajority.Counted
