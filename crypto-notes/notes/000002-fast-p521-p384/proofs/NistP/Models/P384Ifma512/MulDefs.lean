import NistP.Formulas.Doubling.DblLine35m3s
import NistP.Formulas.Addition.MaddLineTripled8m3s
import NistP.Formulas.Shipped.OddMultiplesTwoTablesLanes
import NistP.Formulas.Shipped.Slopes38SumsLanes
import NistP.Formulas.Shipped.SumFromSlopeTripled1m1s
import NistP.Scalar.Recode
import NistP.Spec.Params

/-!
# P-384, 512-bit IFMA: `[k]P` on field elements

The steps of the method on values of a commutative ring: ten doublings, two tables of odd multiples over one
frame, the points of all windows of ten digits in one round of additions, and the accumulator.
-/
namespace NistP.Models.P384Ifma512
open NistP.Formulas

variable {R : Type} [CommRing R]

/-- The accumulator: `T = 3 X`, `N = 2 Y`, `Z`, and the tangent's numerator as `D S + l N`. -/
structure St (R : Type) where
  T : R
  N : R
  Z : R
  D : R
  S : R
  l : R

/-- Minus the double. -/
def dbl (s : St R) : St R :=
  let r := dbl_line3_5m3s.prog.eval [s.T, s.N, s.Z, s.D, s.S, s.l]
  ⟨r.getD 0 0, r.getD 1 0, r.getD 2 0, r.getD 3 0, r.getD 3 0, r.getD 4 0⟩

/-- Minus the sum with the point `e = (3 x, 18 y)`. -/
def add (s : St R) (e : R × R) : St R :=
  let r := madd_line_tripled_8m3s.prog.eval [s.T, s.N, s.Z, e.1, e.2]
  ⟨r.getD 0 0, r.getD 1 0, r.getD 2 0, r.getD 3 0, r.getD 4 0, r.getD 5 0⟩

def cneg (b : Bool) (v : R) : R := if b then -v else v

/-- `Z` is set to 1 after the third, fifth and eighth doubling. -/
def reset (j : Nat) (s : St R) : St R := if j = 3 ∨ j = 5 ∨ j = 8 then { s with Z := 1 } else s

/-- The affine point as a state. -/
def first (x y : R) : St R := ⟨3 * x, 2 * y, 1, 3 * x + 3, x - 1, 0⟩

/-- The state after `j` doublings, `(-2)^j P`. -/
def rows (x y : R) : Nat → St R
  | 0 => first x y
  | j + 1 => dbl (reset j (rows x y j))

/-- The inputs of the table program. -/
def chainIn (r : Nat → St R) : List R :=
  [(r 0).T, (r 2).T, (r 3).T, (r 4).T, (r 5).T, (r 7).T, (r 8).T, (r 9).T,
   (r 0).N, (r 2).N, -(r 3).N, (r 4).N, -(r 5).N, -(r 7).N, (r 8).N, -(r 9).N,
   (r 3).Z, (r 2).N ^ 2, (r 4).N, (r 5).Z, (r 8).Z, (r 7).N ^ 2, (r 9).N, (r 10).Z,
   12 * (r 10).T, 12 * (r 10).N]

/-! ## Digits of an odd `K < 2 ^ 384` -/

/-- The lowest bit of window `w`; window 37 is the top one. -/
def pos (w : Nat) : Nat := if w < 37 then 10 * w else 374
def lo (K w : Nat) : Nat := oddIndex (K + 2 ^ 384) (pos w) 5
def hi (K w : Nat) : Nat := oddIndex (K + 2 ^ 384) (pos w + 5) 5
def differ (K w : Nat) : Bool := oddNeg (K + 2 ^ 384) (pos w) 5 ^^ oddNeg (K + 2 ^ 384) (pos w + 5) 5
/-- Odd windows and the top one are wanted with the other sign. -/
def sign (K w : Nat) : Bool := oddNeg (K + 2 ^ 384) (pos w) 5 ^^ decide (w % 2 = 1)
def short (K : Nat) : Nat := oddIndex K 370 4
def shortSign (K : Nat) : Bool := !oddNeg K 370 4

/-! ## The points of the windows

`t` is the result of the table program: x of `(2 i + 1) P` at `i`, of `32 (2 i + 1) P` at `16 + i`, y of the same at
`32 + i` and `48 + i`, a sixth of the scale at 64.  `u` is the result of the program for the slopes: `m` times the
slope of window `w` at `w`, then `3 m^2`, `18 m^3`, a sixth `q` of the last scale, `q^2`. -/

def slopesIn (t : List R) (K : Nat) : List R :=
  (List.range 38).flatMap (fun w => [t.getD (lo K w) 0, t.getD (16 + hi K w) 0, t.getD (32 + lo K w) 0,
    cneg (differ K w) (t.getD (48 + hi K w) 0)]) ++ [t.getD 64 0]

def entry (t u : List R) (K w : Nat) : R × R :=
  let r := sum_from_slope_tripled_1m1s.prog.eval [u.getD w 0, t.getD (lo K w) 0 * u.getD 38 0,
    t.getD (16 + hi K w) 0 * u.getD 38 0, t.getD (32 + lo K w) 0 * u.getD 39 0]
  (r.getD 0 0, cneg (sign K w) (r.getD 1 0))

def shortEntry (t u : List R) (K : Nat) : R × R :=
  (t.getD (short K) 0 * u.getD 38 0, cneg (shortSign K) (t.getD (32 + short K) 0 * u.getD 39 0))

/-- The top window as a state with `Z = 3` on the curve of the scale `6 q`. -/
def start (e : R × R) (qq : R) : St R :=
  ⟨9 * e.1, 3 * e.2, 3, 27 * (e.1 + 108 * qq), e.1 - 108 * qq, 0⟩

/-- The accumulator after the short window and `j` wide ones. -/
def acc (t u : List R) (K : Nat) : Nat → St R
  | 0 => add (dbl^[4] (start (entry t u K 37) (u.getD 41 0))) (shortEntry t u K)
  | j + 1 => add (dbl^[10] (acc t u K j)) (entry t u K (36 - j))

/-- The last state is `-[K]P`; the sign goes into `Z`. -/
def result (s : St R) (q : R) (minus : Bool) : R × R × R :=
  (12 * s.T, 108 * s.N, 36 * cneg (!minus) q * s.Z)

/-- The whole: Jacobian coordinates of `[k](x, y)`. -/
def coreMul (k : Nat) (x y : R) : R × R × R :=
  let K := makeOdd params384.n k
  let t := odd_multiples_two_tables_lanes.prog.eval (chainIn (rows x y))
  let u := slopes_38_sums_lanes.prog.eval (slopesIn t K.1)
  result (acc t u K.1 37) (u.getD 40 0) K.2

end NistP.Models.P384Ifma512
