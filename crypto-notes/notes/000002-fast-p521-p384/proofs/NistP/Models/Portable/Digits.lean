import NistP.Scalar.Comb

/-!
# The portable design: digits and the schedule of the comb

This file does not import Mathlib, so that code can be proved against these definitions. Both curves share them.
-/
namespace NistP.Models.Portable
open NistP.Sched

/-! ## `[k]P`: signed odd digits of six bits -/

/-- The odd scalar that is multiplied, and whether the result is negated: `k` or `n - k`, and `2 n - b` in place of
the one scalar `b` whose last addition is exceptional, if `b` is below `n`. -/
def recode (n k : Nat) : Nat × Bool :=
  if n.testBit 6 then avoid n (badScalar n 6) (makeOdd n k) else makeOdd n k

/-- `(K - 1) / 2 + 2 ^ (L - 1)` for odd `K`: the bits are the signs of `L` digits `±1`. -/
def halved (L K : Nat) : Nat := K / 2 + 2 ^ (L - 1)

/-- The `i`-th six bits `w` of `h`; the digit is `2 w - 63`. -/
def bits (h i : Nat) : Nat := h / 64 ^ i % 64

/-- The place of the size of the digit `2 w - 63` in the table of odd multiples. -/
def place (w : Nat) : Nat := if 32 ≤ w then w - 32 else 31 - w

/-- The sign with which the first entry is taken, for `m + 1` digits. -/
def flipStart (m : Nat) (minus : Bool) : Bool := if m % 2 = 0 then minus else !minus

/-- The sign for the entry of turn `j` of the loop: every turn changes it. -/
def flipAt (f : Bool) : Nat → Bool
  | 0 => f
  | j + 1 => !flipAt f j

/-! ## `[k]G`: a signed comb of eight tables -/

/-- `cols` columns; table `s` has `teeth s` teeth, the first of which is tooth number `first s`. -/
structure Shape where
  cols : Nat
  teeth : List Nat
  deriving Repr, DecidableEq

def shape384 : Shape := ⟨8, [6, 6, 6, 6, 6, 6, 6, 6]⟩
def shape521 : Shape := ⟨12, [6, 5, 6, 5, 6, 5, 6, 5]⟩

namespace Shape
variable (c : Shape)

def first (s : Nat) : Nat := (c.teeth.take s).sum

/-- The number of teeth of table `s` below the top one. -/
def low (s : Nat) : Nat := c.teeth.getD s 0 - 1

/-- The number of digits `±1`. -/
def digits : Nat := c.cols * c.teeth.sum

/-- The sign of the top tooth of table `s` in column `j`. -/
def top (x s j : Nat) : Bool := x.testBit (c.cols * c.first s + c.cols * c.low s + j)

/-- The bit positions of the lower teeth. -/
def sels (s j : Nat) : List Sel := (List.range (c.low s)).map fun u => .bit (c.cols * c.first s + c.cols * u + j)

/-- The entry that is read: bit `u` is set if tooth `u` has the sign of the top tooth. -/
def place (x s j : Nat) : Nat := index x (c.top x s j) (c.sels s j)

/-- The fifteen steps of turn `t`, which takes column `cols - 1 - t`. -/
def turn (t : Nat) : List Step :=
  let b := 15 * t
  (List.range 8).map (fun s => combLook s (c.cols * c.first s) c.cols (c.low s) (c.cols - 1 - t)) ++
    [.add b (b + 1), .add (b + 2) (b + 3), .add (b + 4) (b + 5), .add (b + 6) (b + 7),
     .add (b + 8) (b + 9), .add (b + 10) (b + 11),
     if t = 0 then .add 12 13 else .col (b - 1) (b + 12) (b + 13)]

/-- The additions of the comb. -/
def schedule : Schedule where
  tables := (List.range 8).map fun s => combTable (c.cols * c.first s) c.cols (c.low s)
  steps := (List.range c.cols).flatMap c.turn
  out := 15 * c.cols - 1

end Shape
end NistP.Models.Portable
