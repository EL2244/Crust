import Common.Dist
/-! # Graupel: the noise sampler

A party draws noise from a table. One draw reads 16 random bytes and gives `k` or `-k`, for `1 ≤ k ≤ 155`, when the
bytes fall in a range of `tableCount 13.2 155 16 k` values out of `2 ^ 128`: that count is the weight of `k` in the
discrete Gaussian of width 13.2 cut at 155, rounded down to a multiple of `2 ^ -128`. It gives 0 otherwise. The table is
built to be close to that Gaussian, but how close is not proved in this file; `Graupel.Literals.Table.table_eq` shows
the table's entries, and `Graupel.Statement.Smudging` states what the parties' noise costs. Wider noise is a weighted
sum of such draws, with weights from a fixed chain. To decrypt its share of a value, a party scales the share, adds
noise and rounds to an integer. -/
noncomputable section
namespace Graupel
open Classical Finset Real

/-! ## One draw from a table -/
/-- The Gaussian weight of the integer `k` at width `s`. -/
def gaussWeight (s : ℝ) (k : ℕ) : ℝ := exp (-(k : ℝ) ^ 2 / (2 * s ^ 2))
/-- The total weight of the integers from `-K` to `K`. -/
def gaussMass (s : ℝ) (K : ℕ) : ℝ := 1 + 2 * ∑ k ∈ Icc 1 K, gaussWeight s k
/-- A draw reads `n` bytes as a sign bit and a number `u`. This many values of `u` give the size `k ≥ 1`. -/
def tableCount (s : ℝ) (K n k : ℕ) : ℕ := ⌊256 ^ n * gaussWeight s k / gaussMass s K⌋₊
/-- Entry `k` of the table: a draw has the size `k` or more when `u` lies below it. -/
def tableEntry (s : ℝ) (K n k : ℕ) : ℕ := ∑ j ∈ Icc k K, tableCount s K n j
/-- One draw at width 13.2. The 16 bytes are read as an integer `x`, low byte first. The low bit of `x` is the sign, and
the size is the number of entries 1 to 155 that lie above `u = x / 2`. -/
def tableScan (v : Fin 16 → Fin 256) : ℤ :=
  let x := ∑ i, (v i).val * 256 ^ i.val
  let size : ℤ := #{k ∈ Icc 1 155 | x / 2 < tableEntry 13.2 155 16 k}
  if x % 2 = 1 then -size else size

/-! ## Wider noise -/
/-- The chain of weights 1, 6, 41, 281 and so on, from index 1: each weight is 7 times the last one less the one before. -/
def chainWeight : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => 7 * chainWeight (k + 1) - chainWeight k
/-- The weights 1 to `i` of the chain, and then the weight `last` unless it is 0. -/
def chainWeights (i last : ℕ) : List ℕ := (List.range' 1 i).map chainWeight ++ if last = 0 then [] else [last]

/-! ## Rounding -/
/-- The integer nearest to `(C + d) / 2 ^ k`, with halves rounded up. `C` is a value and `d` is noise, both on the grid
`2 ^ -k`. -/
def roundGrid (k : ℕ) (C d : ℤ) : ℤ := ⌊(C : ℝ) / 2 ^ k⌋ + ⌊(((C % 2 ^ k : ℤ) : ℝ) + d + 2 ^ k / 2) / 2 ^ k⌋
end Graupel
