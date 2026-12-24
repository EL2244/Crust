import NistP.Protocol.DigitsExec

/-!
# Weights for batch verification (executable definitions)

Maps from random strings to the weights of a batch equation, shaped so that the sum is cheap.
They are design options beside `Exec.Schnorr.weight`.
This file needs no library beyond Lean's core; the theorems are in `Batch.lean`.
-/
namespace NistP.Vartime

/-- `0` is taken as `1`. -/
def nonZero (z : Nat) : Nat := if z = 0 then 1 else z

/-- `m` odd digits `2 z_j - 15` from four bits each, at the places `w j`. -/
def oddDigitWeight (w m z : Nat) : Int :=
  evalDigits w ((radixDigits 4 m z).map fun (b : Nat) => 2 * (b : Int) - 15)

/-- One odd digit from the lowest four bits, at the place that the other bits name. -/
def blockValue (x : Nat) : Int := (2 * ((x % 16 : Nat) : Int) - 15) * 2 ^ (x / 16)

/-- `m` blocks of `w` places, each with one digit at one of `2^e` places, from `4 + e` bits each:
a long weight with few digits. -/
def sparseWeight (w e m z : Nat) : Int := evalDigits w ((radixDigits (4 + e) m z).map blockValue)

/-- The combination `x (b, t) + y (a, s)` of two lattice vectors, as a pair `(u, w)`. -/
def latticeVector (a s b t x y : Int) : Int × Int := (x * b + y * a, x * t + y * s)

/-- The weight `w` of the lattice vector `(u, w)` with the coefficients `xy`, if it passes the
checks: both entries below `B` in size, `w ≠ 0`, and `w c = u` modulo `n`. -/
def latticeWeight (n B : Nat) (c a s b t : Int) (xy : Int × Int) : Option Int :=
  let v := latticeVector a s b t xy.1 xy.2
  if v.1.natAbs < B ∧ v.2.natAbs < B ∧ v.2 ≠ 0 ∧ (v.2 * c - v.1) % n = 0 then some v.2 else none

/-- A coefficient of given parity from `h` random bits: `2 (z - 2^(h-1)) + parity`. -/
def parityCoeff (h : Nat) (parity : Int) (z : Nat) : Int := 2 * ((z : Int) - 2 ^ (h - 1)) + parity

/-- Coefficients from a pair `-X ≤ x < X`, `-Y ≤ y < Y`: `(0, 0)` is replaced by `(X, 0)`; if the
vector is too long, `x` is moved by `2 X` to the other side, and if that is too long, `y` by
`2 Y`. -/
def pickCoeffs (X Y : Int) (fits : Int → Int → Bool) (x y : Int) : Int × Int :=
  let x := if x = 0 ∧ y = 0 then X else x
  if fits x y then (x, y) else
  let x' := if x < 0 then x + 2 * X else x - 2 * X
  if fits x' y then (x', y) else (x, if y < 0 then y + 2 * Y else y - 2 * Y)

example : oddDigitWeight 5 2 0x80 = -15 + 32 * 1 := by decide
example : sparseWeight 24 4 2 0x2f07 = -1 + 2 ^ 24 * (15 * 4) := by decide

end NistP.Vartime
