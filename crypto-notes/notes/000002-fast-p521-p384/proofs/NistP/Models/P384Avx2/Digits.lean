import NistP.Spec.Params
import NistP.Scalar.Recode
import NistP.Scalar.Schedule

/-!
# P-384 on four lanes of double-precision floating point: digits

The recodings of `[k]P` and `[k]G`, on natural numbers. This file does not import Mathlib.
-/
namespace NistP.Models.P384Avx2

/-- The signs of the odd one of `k` and `n - k`. -/
def signs (k : Nat) : Nat := (makeOdd params384.n k).1 / 2 + 2 ^ 383

/-- Whether the result is negated. -/
def negated (k : Nat) : Bool := (makeOdd params384.n k).2

/-! ## `[k]P` -/

/-- The four signs that lane `j` reads for column `c`. -/
def digit (s j c : Nat) : Nat := (s >>> (96 * j + 2 * c)) % 4 + 4 * ((s >>> (96 * j + 48 + 2 * c)) % 4)

/-- The entry of a table that four signs choose; it is negated for `d < 8`. -/
def place (d : Nat) : Nat := if 8 ≤ d then d - 8 else 7 - d

/-! ## `[k]G` -/

/-- The signs of `k + offset` sum to `2 k - n`. -/
def offset : Nat := (2 ^ 384 - 1 - params384.n) / 2

/-- The top tooth of table `t` in column `c`, and the lower teeth. -/
def top (t c : Nat) : Sched.Sel := .bit (48 * t + 40 + c)
def low (t c : Nat) : List Sched.Sel := (List.range 5).map fun u => .bit (48 * t + 8 * u + c)

end NistP.Models.P384Avx2
