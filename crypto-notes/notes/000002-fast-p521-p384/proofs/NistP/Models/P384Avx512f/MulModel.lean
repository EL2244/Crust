import NistP.Models.P384Avx512f.Lanes
import NistP.Formulas.Shipped.PlaneEnterTwiceOrdinate
import NistP.Formulas.Doubling.PlaneDblTwoTerms5m3s
import NistP.Formulas.Shipped.PlaneReadScaled
import NistP.Formulas.Shipped.PlaneReadPowers
import NistP.Formulas.Shipped.FourDifferences
import NistP.Formulas.Shipped.Odd15Foreign
import NistP.Formulas.Shipped.Column8OneLane
import NistP.Formulas.Shipped.Column8TwoLanes
import NistP.Formulas.Shipped.TangentOverFrame
import NistP.Formulas.Shipped.DoubleTwiceOpen
import NistP.Formulas.Shipped.DoubleTwiceLast
import NistP.Formulas.Shipped.AddTangentOpen
import NistP.Formulas.Shipped.WindowEndPlain

/-!
# P-384 in eight lanes of double-precision floating point: `[k] P` on field elements (the model)

One chain of consecutive doublings in the slope plane passes through the points `2 ^ (48 j) P`. Their odd multiples up to 15 are
made one point a lane, at one scale. The 96 digits of four bits form twelve columns of eight; the columns' sums are
joined by `A = 16 A + S`.
-/
namespace NistP.Models.P384Avx512f
open NistP.Formulas NistP.Sched

/-- The odd one of `k` and `n - k`, and whether the result is negated. -/
def oddScalar (k : Nat) : Nat × Bool := makeOdd params384.n k

/-- The number whose groups `v` of four bits give the digits `2 v - 15`. -/
def mulSigns (k : Nat) : Nat := ((oddScalar k).1 + 2 ^ 384) >>> 1

/-- The one odd scalar whose last addition would meet equal points. -/
def special : Nat := 0xffffffffffe1ffffffffffe1ffffffffffe1ffffffffffe1c7634d81f4292ddf581a0dac48b0a77aecf2196accc5296d

/-- The sign and the lower bits of digit `c` of point `j`. -/
def digitTop (j c : Nat) : Sel := .bit (48 * j + 4 * c + 3)

def digitLow (j c : Nat) : List Sel := (List.range 3).map fun v => .bit (48 * j + 4 * c + v)

/-- The point of a lane, and the lane of a point. -/
def lanePoint (l : Nat) : Nat := 4 * (l % 2) + l / 2

def pointLane (j : Nat) : Nat := 2 * (j % 4) + j / 4

variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

def twice (a : R) : R := ((2 : Int) : R) * a

/-- The states `[H, K, S, eta]` of the run: `S`, `H - K` and `K - S` are the coordinates of the slope plane. -/
def run (x y : R) : Nat → List R
  | 0 => (plane_enter_twice_ordinate.prog.eval [x, twice y]).take 4
  | i + 1 => (plane_dbl_two_terms_5m3s.prog.eval (run x y i)).take 4

section Tables
variable (st : Nat → List R)

/-- The factor of the doubling after state `i`. -/
def factor (i : Nat) : R := nth (plane_dbl_two_terms_5m3s.prog.eval (st i)) 4

/-- `Q` and `3 Q` for the point `Q` of lane `l`. -/
def low (l : Nat) : List R :=
  let i := 48 * lanePoint l
  plane_read_scaled.prog.eval
    [nth (st i) 0, nth (st i) 2, nth (st i) 1, nth (st (i + 1)) 2, nth (st (i + 1)) 1, factor st i, factor st (i + 1)]

/-- `4 Q` and `12 Q`, with the cube and the fourth power of the denominator. -/
def high (l : Nat) : List R :=
  let s := st (48 * lanePoint l + 2)
  plane_read_powers.prog.eval [nth s 0, nth s 2, nth s 1, nth s 3]

/-- What lane `l` gives to the common scale. -/
def share (l : Nat) : R :=
  nth (four_differences.prog.eval
    [nth (low st l) 0, nth (low st l) 2, nth (high st l) 0, nth (high st l) 2, nth (high st l) 5]) 0

/-- `[x₁, y₁, x₃, y₃, .., x₁₅, y₁₅]` over the frame `prodAll (share st)`. -/
def table (l : Nat) : List R :=
  odd_15_foreign.prog.eval (low st l ++ (high st l).take 4 ++ [others (share st) l * nth (high st l) 4])

/-- Four times the scale. -/
def frame4 : R := ((4 : Int) : R) * prodAll (share st)

end Tables

/-- The sum `[x, y, z]` of column `c`; its denominator is `z g` for `g` four times the scale. -/
def column (tbl : Nat → List R) (k c : Nat) : List R :=
  (if c < 8 then column_8_one_lane.prog else column_8_two_lanes.prog).eval (eightArgs fun j =>
    pick (fun i => (nth (tbl (pointLane j)) (2 * i), nth (tbl (pointLane j)) (2 * i + 1))) (mulSigns k)
      (digitTop j c) (digitLow j c))

/-- The numerator `3 x^2 - 3 (z g)^4` of the tangent's slope. -/
def tangent (g : R) (a : List R) : R := nth (tangent_over_frame.prog.eval [nth a 0, nth a 2, g]) 0

/-- Sixteen times the state `[X, N, L, H, C]` (tangent coordinates with `Z = H C`, on the curve of the scale `g`) plus
the point `a = [x, y, z]`; `zz` is `2 z`, or `2 z g`. -/
def window (s : List R) (zz : R) (a : List R) : List R :=
  add_tangent_open.prog.eval (double_twice_last.prog.eval (double_twice_open.prog.eval s) ++
    [zz, twice (nth a 1), nth a 2, nth a 0])

/-- The states of Horner's rule; the last window takes the scale into the denominator. -/
def horner (col : Nat → List R) (g : R) : Nat → List R
  | 0 => [nth (col 11) 0, twice (nth (col 11) 1), tangent g (col 11), ((1 : Int) : R), nth (col 11) 2]
  | i + 1 =>
    let a := col (10 - i)
    window (horner col g i) (if i = 10 then twice (nth a 2) * g else twice (nth a 2)) a

/-- The result from the last state `s`, or twice the lowest column `a` for the special scalar. -/
def finish (half g : R) (k : Nat) (s a : List R) : List R :=
  let sign := fun v : R => if (oddScalar k).2 then -v else v
  let n := twice (nth a 1)
  let t := n * n * nth a 0
  window_end_plain.prog.eval <|
    if (oddScalar k).1 = special then
      [n * (nth a 2 * g), sign (tangent g a), sign (-(n * n * (n * n))), -twice t, ((1 : Int) : R), t, half]
    else [nth s 3, sign ((0 : Int) : R), sign (nth s 1), nth s 0, nth s 4, t, half]

/-- `[k] P` from the tables and four times their frame. -/
def fromTables (half g : R) (tbl : Nat → List R) (k : Nat) : List R :=
  finish half g k (horner (column tbl k) g 11) (column tbl k 0)

/-- `[k] (x, y)` as Jacobian `[X, Y, Z]`. -/
def coreMul (half : R) (k : Nat) (x y : R) : List R :=
  fromTables half (frame4 (run x y)) (table (run x y)) k

end NistP.Models.P384Avx512f
