import NistP.Models.P384Ifma512.MulDefs
import NistP.Formulas.Shipped.Odd15FourPointsLanes
import NistP.Formulas.Shipped.ThreeColumnsToPairs
import NistP.Formulas.Shipped.ThreePairsForeign

/-!
# P-384, IFMA-512 design, variable time: sums of four multiples on field elements (the model)

The sum `± u P ± v Q ± (w₀ G + w₁ H)`, `H = 2 ^ 192 G`, has 24 columns of eight bits. A column adds six points: odd
multiples below 16 of `P, 16 P, Q, 16 Q` and odd multiples below 256 of `G` and `H`. Lane `l` makes the columns
`l, 8 + l, 16 + l`; all end over one denominator `s`. Horner's rule joins them. Nothing is tested on the way.
-/
namespace NistP.Models.Vartime.P384Ifma512
open NistP.Formulas NistP.Models.P384Ifma512

/-- The signs `± 1` of the digits of four numbers, as bits, and the signs of the three terms. -/
structure Digits where
  bits : Nat → Nat
  sign : Nat → Bool

def Digits.of (u v w₀ w₁ : Nat) (s₀ s₁ s₂ : Bool) : Digits :=
  ⟨fun i => [u, v, w₀, w₁].getD i 0, fun i => [s₀, s₁, s₂].getD i false⟩

def byte (s c : Nat) : Nat := s / 256 ^ c % 256

/-- The bits `v` of table `t` in column `c`; the digit is `2 v - 15` for `t < 4`, else `2 v - 255`. -/
def Digits.value (d : Digits) (t c : Nat) : Nat :=
  if t < 4 then (if t % 2 = 0 then byte (d.bits (t / 2)) c % 16 else byte (d.bits (t / 2)) c / 16)
  else byte (d.bits (t - 2)) c

def half (t : Nat) : Nat := if t < 4 then 8 else 128

def Digits.index (d : Digits) (t c : Nat) : Nat :=
  if half t ≤ d.value t c then d.value t c - half t else half t - 1 - d.value t c

/-- The sign of the accumulator alternates, so the odd columns below the highest are made negated. -/
def flip (c : Nat) : Bool := c % 2 = 1 ∧ c ≠ 23

def Digits.minus (d : Digits) (t c : Nat) : Bool := (decide (d.value t c < half t) ^^ d.sign (t / 2)) ^^ flip c

variable {R : Type} [CommRing R]

/-- The state after `j` doublings; `Z` is set to 1 after the fourth. -/
def chain (s : St R) : Nat → St R
  | 0 => s
  | j + 1 => dbl (if j = 4 then { chain s j with Z := 1 } else chain s j)

/-- The tables from the chains `p`, `q` of two points whose first states are over `1` and `f`. -/
def tables (p q : Nat → St R) (f : R) : List R :=
  odd_15_four_points_lanes.prog.eval
    [(p 2).T, (p 6).T, (q 2).T, (q 6).T, (p 3).T, (p 7).T, (q 3).T, (q 7).T,
     (p 2).N, (p 6).N, (q 2).N, (q 6).N, -(p 3).N, -(p 7).N, -(q 3).N, -(q 7).N,
     (p 2).Z, (p 6).Z, (q 2).Z, (q 6).Z, (p 3).Z, (p 7).Z, (q 3).Z, (q 7).Z,
     (p 0).T, (p 4).T, (q 0).T, (q 4).T, (p 0).N, (p 4).N, (q 0).N, (q 4).N, 1, (p 4).Z, f, f * (q 4).Z]

section Columns
variable (T : List R) (g : Nat → Nat → R × R) (d : Digits)

/-- The point of table `t` in column `c`; `g 0` and `g 1` are the constant tables. -/
def point (t c : Nat) : R × R :=
  let i := d.index t c
  let e := if t < 4 then (T.getD (16 * t + 2 * i) 0, T.getD (16 * t + 2 * i + 1) 0) else g (t - 4) i
  (e.1, cneg (d.minus t c) e.2)

def six (c : Nat) : List R :=
  [(point T g d 0 c).1, (point T g d 0 c).2, (point T g d 1 c).1, (point T g d 1 c).2, (point T g d 2 c).1,
   (point T g d 2 c).2, (point T g d 3 c).1, (point T g d 3 c).2, (point T g d 4 c).1, (point T g d 4 c).2,
   (point T g d 5 c).1, (point T g d 5 c).2]

/-- Three pairs of points in lane `l`, half their denominator, and the lane's factor of the last denominator. -/
def front (l : Nat) : List R :=
  three_columns_to_pairs.prog.eval (six T g d l ++ six T g d (8 + l) ++ six T g d (16 + l) ++ [T.getD 64 0])

end Columns

def two (g : Nat → R) (i : Nat) : R := g i * g (i + 4)

def four (g : Nat → R) (i : Nat) : R := two g (2 * i) * two g (2 * i + 1)

/-- The product over the lanes other than `l`. -/
def others (g : Nat → R) (l : Nat) : R := g (l ^^^ 4) * (two g (l % 4 ^^^ 1) * four g (1 - l % 4 / 2))

def all (g : Nat → R) : R := four g 0 * four g 1

/-- Column `c` as `(3 x, 18 y)`, from the results `a` of `front`. -/
def column (a : Nat → List R) (c : Nat) : R × R :=
  let r := three_pairs_foreign.prog.eval ((a (c % 8)).take 12 ++ [others (fun l => (a l).getD 13 0) (c % 8)])
  (r.getD (2 * (c / 8)) 0, r.getD (2 * (c / 8) + 1) 0)

/-- The accumulator after `j` columns below the highest, over `s`. -/
def horner (col : Nat → R × R) (s : R) : Nat → St R
  | 0 => ⟨9 * (col 23).1, 3 * (col 23).2, 3, 27 * ((col 23).1 + 3 * s ^ 2), (col 23).1 - 3 * s ^ 2, 0⟩
  | j + 1 => add (dbl^[8] (horner col s j)) (col (22 - j))

/-- The sum from the results of `front`; the last state is its negative. -/
def finish (a : Nat → List R) : R × R × R :=
  let s := 4 * all fun l => (a l).getD 13 0
  let r := horner (column a) s 23
  (12 * r.T, 108 * r.N, -6 * s * r.Z)

/-- The bits of the digits `± 1` of an odd number below `2 ^ m`. -/
def signBits (m k : Nat) : Nat := k / 2 + 2 ^ (m - 1)

/-- The digits for `[a] G + [b] P`. -/
def digitsMul2 (a b : Nat) : Digits :=
  let x := makeOdd params384.n a
  let y := makeOdd params384.n b
  .of (signBits 384 y.1 % 2 ^ 192) (signBits 384 y.1 / 2 ^ 192) (signBits 384 x.1 % 2 ^ 192)
    (signBits 384 x.1 / 2 ^ 192) y.2 y.2 x.2

/-- The tables for `P` and `Q = 2 ^ 192 P`. -/
def tablesMul2 (x y : R) : List R :=
  let p := chain (first x y)
  let q := dbl^[185] (p 7)
  tables p (chain { q with Z := 1 }) ((p 4).Z * q.Z)

/-- `[a] G + [b] (x, y)`, Jacobian; `Z = 0` if inconclusive. -/
def coreMul2 (g : Nat → Nat → R × R) (a b : Nat) (x y : R) : R × R × R :=
  finish (front (tablesMul2 x y) g (digitsMul2 a b))

/-- The digits for `± [k₀] P ± [k₁] Q ± ([k₂] G + [k₃] H)`; `m i` is set for minus. -/
def digitsHalf (k₀ k₁ w : Nat) (m : Nat → Bool) : Digits :=
  let x := makeOdd params384.n w
  .of (signBits 192 k₀) (signBits 192 k₁) (signBits 384 x.1 % 2 ^ 192) (signBits 384 x.1 / 2 ^ 192) (m 0) (m 1)
    (m 2 ^^ x.2)

/-- The sum with half-size numbers, for inputs that pass the tests. -/
def sumHalf (g : Nat → Nat → R × R) (k : Nat → Nat) (m : Nat → Bool) (p q : R × R) : R × R × R :=
  finish (front (tables (chain (first p.1 p.2)) (chain (first q.1 q.2)) 1) g
    (digitsHalf (k 0) (k 1) (k 2 + 2 ^ 192 * k 3) m))

/-- The tests on the numbers and their signs. -/
def HalfOk (k : Nat → Nat) (m : Nat → Bool) : Prop :=
  k 0 % 2 = 1 ∧ k 1 % 2 = 1 ∧ (∀ i < 4, k i < 2 ^ 192) ∧ m 2 = m 3 ∧
    ((k 2 + 2 ^ 192 * k 3) % 2 = 1 ∨ k 2 + 2 ^ 192 * k 3 ≤ params384.n)

instance (k m) : Decidable (HalfOk k m) := by unfold HalfOk; infer_instance

/-- The sum with half-size numbers, Jacobian; `Z = 0` if inconclusive. For inputs that fail the tests the method may leave
other values in `X` and `Y`. The model describes the method for numbers below `2 ^ 384`. -/
def coreHalf (g : Nat → Nat → R × R) (k : Nat → Nat) (m : Nat → Bool) (good : Bool) (p q : R × R) : R × R × R :=
  if good ∧ HalfOk k m then sumHalf g k m p q else (0, 0, 0)

end NistP.Models.Vartime.P384Ifma512
