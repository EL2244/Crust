import Common.Ladder.Statement.OneOracle
/-! # A ranking of the challenges

The reduction to the published form of SelfTargetMSIS maps numbers to challenges (nth, to label a short string) and
challenges to numbers (index, to draw a string with a given label and to read uniform numbers from challenges). Both maps
go coefficient by coefficient, with 0 before 1 before -1. Each takes 256 steps, and a step compares or adds counts below
2^226, which a circuit would take from one row of a table with 256 rows of 50 entries. Both run inside each quantum query, where a circuit reads each
row whole, about 2^20 bits in all. No claim counts these steps, so the cost is read from the definitions. -/
namespace Quantum.Ranking
open Common Finset

/-- The number of challenges of weight k among n coefficients. -/
def count (n k : ℕ) : ℕ := n.choose k * 2 ^ k
/-- The coefficients of the challenge number r, for r below count n k. -/
def unrank : (n k r : ℕ) → List ℤ
  | 0, _, _ => []
  | n + 1, 0, r => 0 :: unrank n 0 r
  | n + 1, k + 1, r =>
    if r < count n (k + 1) then 0 :: unrank n (k + 1) r
    else if r < count n (k + 1) + count n k then 1 :: unrank n k (r - count n (k + 1))
    else -1 :: unrank n k (r - count n (k + 1) - count n k)
/-- The number of a challenge of weight k. It does not test that its input is one. -/
def index : (n k : ℕ) → (Fin n → ℤ) → ℕ
  | 0, _, _ => 0
  | n + 1, 0, v => index n 0 (Fin.tail v)
  | n + 1, k + 1, v =>
    if v 0 = 0 then index n (k + 1) (Fin.tail v)
    else if v 0 = 1 then count n (k + 1) + index n k (Fin.tail v)
    else count n (k + 1) + count n k + index n k (Fin.tail v)
/-- The map that Cells and Alone put in for the parameter rank of the reduction. -/
def nth (r : ℕ) (i : Fin 256) : ℤ := (unrank 256 49 r).getD i 0
/-- nth is one to one from the numbers below #Ball onto the challenges, index undoes it, and the table is small. -/
def Ranks : Prop := Set.BijOn nth (Set.Iio #Ball) Ball ∧ (∀ c ∈ Ball, nth (index 256 49 c) = c) ∧
  (∀ r < #Ball, index 256 49 (nth r) = r) ∧ #Ball = count 256 49 ∧ ∀ n ≤ 256, ∀ k ≤ 49, count n k < 2 ^ 226
end Quantum.Ranking
