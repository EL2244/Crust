import NistP.Scalar.Recode

/-!
# Odd digits at shared positions (executable definitions)

All scalars of a sum are cut at the same positions `0 = p_0 < p_1 < … < p_m`, given by their gaps
`g i = p_(i+1) - p_i`. This file needs no library beyond Lean's core; the theorems are in `Columns.lean`.
-/
namespace NistP.Vartime

/-- The position of column `i`: the sum of the gaps below it. -/
def position (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => position g i + g i

/-- The digit in column `i ≤ m` of the part of `K` from bit `q` on; the top column `m` has all
that is left. -/
def columnDigitFrom (K q : Nat) (g : Nat → Nat) (m i : Nat) : Int :=
  if i < m then oddDigit K (q + position g i) (g i) else oddPrefix K (q + position g m)

/-- The digit of `K` in column `i ≤ m`. -/
def columnDigit (K : Nat) (g : Nat → Nat) (m i : Nat) : Int := columnDigitFrom K 0 g m i

/-- `89 = 1 - 2^3 + 3 · 2^5` -/
example : (List.range 3).map (columnDigit 89 (fun i => [3, 2].getD i 0) 2) = [1, -1, 3] := by decide

end NistP.Vartime
