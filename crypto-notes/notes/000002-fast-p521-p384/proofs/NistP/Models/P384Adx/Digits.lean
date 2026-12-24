import NistP.Scalar.Recode
import NistP.Spec.Params

/-!
# P-384 with 64-bit multiplications: the digits of the scalar

This file does not import Mathlib, so that machine code can be proved against these definitions.
-/
namespace NistP.Models.P384Adx

/-- The odd scalar that is multiplied, and whether the result is negated: the odd one of `k` and `n - k`, but `n + u`
in place of `n - u` for `u < 2 ^ 8`, which avoids the exceptional scalar `n - 102`. -/
def recode (k : Nat) : Nat × Bool := makeOddAway 8 params384.n k

/-- The number whose groups of six bits are the digits. -/
def halved (k : Nat) : Nat := (recode k).1 / 2 + 2 ^ 383

/-- Six bits `w`; the digit is `2 w - 63`. -/
def bits (k i : Nat) : Nat := halved k / 64 ^ i % 64

/-- The place of the digit's size in the table of odd multiples. -/
def place (k i : Nat) : Nat := if 32 ≤ bits k i then bits k i - 32 else 31 - bits k i

/-- Whether the entry is negated. Each of the 63 windows negates the running point, so the top digit (`i = 63`) and
the digits at even places enter with the other sign. -/
def flip (k i : Nat) : Bool :=
  (decide (bits k i < 32) ^^ (recode k).2) ^^ decide (i % 2 = 0 ∨ i = 63)

end NistP.Models.P384Adx
