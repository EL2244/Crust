import Mathlib
/-! # The program that bounds the moment of five classes

Five times the mass of a class is `1 + 2 κ u + 2 κ⁴ (2 u² - 1)` up to a small error, where `u` is the cosine of one of five evenly spaced angles. The program
expands the power of order `α` by the binomial series as a polynomial in `u`, and takes the means of the powers of `u`. All numbers are exact fractions. -/
namespace Ml87.Pingo.Lift.Size
open Finset

/-- The binomial coefficients of `α`. -/
def bin (α : ℚ) : ℕ → ℚ | 0 => 1 | k + 1 => bin α k * (α - k) / (k + 1)
def add : List ℚ → List ℚ → List ℚ | [], q => q | p, [] => p | a :: p, b :: q => (a + b) :: add p q
/-- The product with `e + A u + C u²`. -/
def times (e A C : ℚ) (p : List ℚ) : List ℚ := add (p.map (e * ·)) (0 :: add (p.map (A * ·)) (0 :: p.map (C * ·)))
/-- The terms `j` to `j + n - 1` of the series at `x = e + A u + C u²`, over `x^j`. -/
def series (α e A C : ℚ) : ℕ → ℕ → List ℚ | _, 0 => [] | j, n + 1 => add [bin α j] (times e A C (series α e A C (j + 1) n))
/-- The part of the mean of `u^k` that reads no angle, and the largest size of the rest. -/
def mid (k : ℕ) : ℚ := if k % 2 = 0 then k.choose (k / 2) / 2 ^ k else 0
def side (k : ℕ) : ℚ := (((List.range (k + 1)).map fun j => if 2 * j ≠ k ∧ (k + 3 * j) % 5 = 0 then k.choose j else 0).sum : ℕ) / 2 ^ k
def weigh (f : ℕ → ℚ → ℚ) : ℕ → List ℚ → ℚ | _, [] => 0 | k, a :: p => f k a + weigh f (k + 1) p
def taylor (z : ℚ) : ℕ → ℚ | 0 => 0 | n + 1 => taylor z n + z ^ n / n.factorial
/-- Bounds on `e^z` for `z` in `[0, 1]`. -/
def expLo (z : ℚ) : ℚ := ⌊taylor z 20 * 10 ^ 30⌋ / 10 ^ 30
def expHi (z : ℚ) : ℚ := ⌈(taylor z 20 + z ^ 20 * 21 / (Nat.factorial 20 * 20)) * 10 ^ 30⌉ / 10 ^ 30
/-- `2 π² a²/(25 · 16)`, from below and from above. -/
def zLo (a : ℚ) : ℚ := ⌊3.14159265358979323846 ^ 2 * a ^ 2 / 200 * 10 ^ 20⌋ / 10 ^ 20
def zHi (a : ℚ) : ℚ := ⌈3.14159265358979323847 ^ 2 * a ^ 2 / 200 * 10 ^ 20⌉ / 10 ^ 20
def eta : ℚ := 1 / 10 ^ 15
/-- `k` lies within `η` of `κ = exp(-2 π² a²/25)`. -/
def Close (a k : ℚ) : Prop := 0 < a ∧ 0 ≤ zLo a ∧ zHi a ≤ 1 ∧ eta ≤ k ∧ k + eta ≤ 1 / 10 ∧ 1 ≤ (k + eta) * expLo (zLo a) ^ 16 ∧ (k - eta) * expHi (zHi a) ^ 16 ≤ 1
instance (a k) : Decidable (Close a k) := by unfold Close; infer_instance
/-- The error of the two terms, the largest size of `x`, and the rest of the series after 14 terms. -/
def err (k : ℚ) : ℚ := 3 * eta + 3 * (k + eta) ^ 9
def reach (k : ℚ) : ℚ := err k + 2 * k + 2 * k ^ 4
def rest (α k : ℚ) : ℚ := 2 * |bin α 14| * reach k ^ 14
/-- The moment is at most `e^ℓ` at each centre. -/
def Up (a α k ℓ : ℚ) : Prop := Close a k ∧ 0 ≤ α ∧ α * reach k ≤ 7 ∧ 0 ≤ ℓ ∧
  weigh (fun j c => c * mid j + |c| * side j) 0 (series α (err k - 2 * k ^ 4) (2 * k) (4 * k ^ 4) 0 14) + rest α k ≤ expLo ℓ
/-- The moment is at least `e^ℓ` at the centre 0. -/
def Down (a α k ℓ : ℚ) : Prop := Close a k ∧ 0 ≤ α ∧ α * reach k ≤ 7 ∧ 0 ≤ ℓ ∧ ℓ ≤ 1 ∧
  expHi ℓ ≤ weigh (fun j c => c * (mid j + side j)) 0 (series α (-err k - 2 * k ^ 4) (2 * k) (4 * k ^ 4) 0 14) - rest α k
instance (a α k ℓ) : Decidable (Up a α k ℓ) := by unfold Up; infer_instance
instance (a α k ℓ) : Decidable (Down a α k ℓ) := by unfold Down; infer_instance
end Ml87.Pingo.Lift.Size
