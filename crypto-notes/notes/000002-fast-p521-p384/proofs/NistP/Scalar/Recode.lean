/-!
# Recodings of the scalar (definitions)

Everything here is computable and imports nothing beyond Lean's core, so that machine code can be
proved against it.  The theorems are in `RecodeThm`, `RecodeSigned`, `RecodeBooth`, `Merge` and the
`Window*` files.

* Regular recoding into signed odd digits: Okeya and Takagi (CT-RSA 2003); Joye and Tunstall,
  "Exponent recoding and regular exponentiation algorithms" (AFRICACRYPT 2009).
* The form with all digits `±1`: Hedabou, Pinel and Bénéteau (ISPEC 2005); Hamburg, "Fast and
  compact elliptic-curve cryptography" (ePrint 2012/309).  Related sign-aligned forms: Feng, Zhu, Xu
  and Li (ePrint 2005/222); Faz-Hernández, Longa and Sánchez (ePrint 2013/158).
* Signed digits with zero: Booth, "A signed binary multiplication technique" (1951), in windows as in
  Gueron and Krasnov (ePrint 2013/816).
* `2 R + T` as `(R + T) + R`: Eisenträger, Lauter and Montgomery (CT-RSA 2003, ePrint 2002/112).
-/
namespace NistP

/-! ## Making the scalar odd -/

/-- `k` if it is odd, otherwise `n - k`; the flag says that the result is to be negated. -/
def makeOdd (n k : Nat) : Nat × Bool :=
  if k % 2 = 1 then (k, false) else (n - k, true)

/-- The odd one of `n + k` and `2 n - k`: a representative in `[n, 2 n]`. -/
def makeOddHigh (n k : Nat) : Nat × Bool :=
  if k % 2 = 1 then (2 * n - k, true) else (n + k, false)

/-- `k` if it is below `2 ^ t`, otherwise `n - k`.  The caller multiplies by
`K ||| 1` and subtracts the point at the end if `K` is even. -/
def makeShort (t n k : Nat) : Nat × Bool :=
  if k < 2 ^ t then (k, false) else (n - k, true)

/-- Replace the scalar `bad` by `2 n - bad`, its negative modulo `n`, and turn the flag. -/
def avoid (n bad : Nat) (x : Nat × Bool) : Nat × Bool :=
  if x.1 = bad then (2 * n - bad, !x.2) else x

/-- `makeOdd`, but results within `2 ^ c` below `n` are replaced by their negatives above `n`: with `u` the
even one of `k` and `n - k`, the result is `n - u`, or `n + u` where `u < 2 ^ c`. -/
def makeOddAway (c n k : Nat) : Nat × Bool :=
  let x := makeOdd n k
  if n - x.1 < 2 ^ c then (2 * n - x.1, !x.2) else x

/-- `+1` or `-1`. -/
def sgn (neg : Bool) : Int := if neg then -1 else 1

/-! ## Signed odd digits -/

/-- The value of all digits from bit `p` on. -/
def oddPrefix (K p : Nat) : Nat := (K >>> p) ||| 1

/-- The signed odd digit of width `w` at bit `p`, from the `w + 1` bits there. -/
def oddDigit (K p w : Nat) : Int := ((oddPrefix K p % 2 ^ (w + 1) : Nat) : Int) - (2 ^ w : Nat)

/-- The `w` bits of `K` from bit `p` on. -/
def bitsAt (K p w : Nat) : Nat := (K >>> p) % 2 ^ w

/-- Whether the digit is negative: bit `p + w` of `K` is clear. -/
def oddNeg (K p w : Nat) : Bool := !K.testBit (p + w)

/-- The index `(|d| - 1) / 2` of the digit in a table of the odd multiples `1, 3, 5, ..`:
the `w - 1` bits above bit `p`, inverted if the digit is negative. -/
def oddIndex (K p w : Nat) : Nat :=
  (bitsAt K (p + 1) (w - 1)) ^^^ (if oddNeg K p w then 2 ^ (w - 1) - 1 else 0)

/-- Sign mask and index as 64-bit code computes them from `m`, the `w` bits above bit `p`:
`neg = -((m >> (w-1)) ^ 1)` and `(m ^ neg) & (2^(w-1) - 1)`. -/
def oddWord (w : Nat) (m : BitVec 64) : BitVec 64 × BitVec 64 :=
  let neg := -((m >>> (w - 1)) ^^^ 1#64)
  ((m ^^^ neg) &&& ((1#64 <<< (w - 1)) - 1#64), neg)

/-- The `m` digits of width `w`, lowest first (the top digit is `oddPrefix K (w * m)`). -/
def oddDigits (K w m : Nat) : List Int := (List.range m).map fun i => oddDigit K (w * i) w

/-- `d₀ + 2^w (d₁ + 2^w (.. + 2^w top))`. -/
def hornerVal (w : Nat) (top : Int) : List Int → Int
  | [] => top
  | d :: ds => d + 2 ^ w * hornerVal w top ds

/-- The one odd scalar below `3 n` (roughly) for which the last addition of a window method whose
lowest window has width `w` adds a point to itself: `n` with bits `1 .. w` inverted. -/
def badScalar (n w : Nat) : Nat := n + 2 ^ (w + 1) - 2 * (n % 2 ^ (w + 1))

/-! ## All digits `±1`

For odd `K < 2 ^ t`, `K` is the sum of `e i * 2 ^ i` over `i < t`, with `e i = +1` if bit `i` of
`signBits t K` is set and `-1` if not.  A set of bit positions is a bit mask `M`. -/

/-- The signs of the `t` digits `±1` of an odd `K < 2 ^ t`. -/
def signBits (t K : Nat) : Nat := (K + 2 ^ t) >>> 1

/-- The sum of `±2 ^ i` over the bits `i` of `M`, with the sign given by bit `i` of `H`. -/
def sval (H M : Nat) : Int := 2 * ((H &&& M : Nat) : Int) - (M : Int)

/-- The mask of `w` bit positions from `p` on. -/
def span (p w : Nat) : Nat := (2 ^ w - 1) <<< p

/-! ## Booth digits -/

/-- Bit `p - 1` of `K`, and `0` for `p = 0`. -/
def bitBelow (K p : Nat) : Nat := ((2 * K) >>> p) % 2

/-- The value of all Booth digits from bit `p` on. -/
def boothPrefix (K p : Nat) : Nat := K >>> p + bitBelow K p

/-- The Booth digit of width `w` at bit `p`, from the `w + 1` bits `p - 1 .. p + w - 1`. -/
def boothDigit (K p w : Nat) : Int :=
  ((bitsAt K p w + bitBelow K p : Nat) : Int) - ((2 ^ w * bitBelow K (p + w) : Nat) : Int)

/-- Sign and size of a Booth digit as code computes them from `x`, the `w + 1` bits
`p - 1 .. p + w - 1`: with `s` the top bit, `y = x` or `2^(w+1) - 1 - x`, the size is
`(y >> 1) + (y & 1)`. -/
def boothSplit (w x : Nat) : Nat × Bool :=
  let s := x.testBit w
  let y := if s then 2 ^ (w + 1) - 1 - x else x
  (y >>> 1 + y % 2, s)

/-- The one scalar below `n` for which the last addition of a Booth window method can add a point to itself;
it does so exactly if `n % 2 ^ w ≤ 2 ^ (w - 1)`. -/
def boothBad (n w : Nat) : Nat := n - 2 * (n % 2 ^ w)

/-! ## Chains of doublings and additions on integers -/

/-- One step of a chain on an accumulator `R`: `2 R`, `R + T`, or `2 R + T` by way of `R + T`
("fused"; a routine that doubles and then adds counts as two steps). -/
inductive Op.{u} (α : Type u) where
  | dbl
  | add (e : α)
  | dblAdd (e : α)
  deriving Repr, DecidableEq

/-- The step on multiples of one point. -/
def Op.val (a : Int) : Op Int → Int
  | .dbl => 2 * a
  | .add d => a + d
  | .dblAdd d => 2 * a + d

/-- Windows of the given widths, the highest first: `w` doublings and one addition each. -/
def oddOps (K : Nat) : List Nat → List (Op Int)
  | [] => []
  | w :: ws => List.replicate w .dbl ++ .add (oddDigit K ws.sum w) :: oddOps K ws

/-- The same with the last doubling of each window and its addition fused. -/
def oddOpsFused (K : Nat) : List Nat → List (Op Int)
  | [] => []
  | w :: ws => List.replicate (w - 1) .dbl ++ .dblAdd (oddDigit K ws.sum w) :: oddOpsFused K ws

/-- The side condition on sizes for scalars up to `B`: everything before the last addition stays
below `n`, and the last addition below `3 n`. -/
def windowsFit (n B : Nat) : List Nat → Bool
  | [] => true
  | [w] => 1 ≤ w && 2 ^ w < n && B >>> w + 1 < n && B + 2 ^ (w + 1) < 3 * n
  | w :: w' :: ws => 1 ≤ w && B >>> (w' :: ws).sum + 2 ^ (w + 1) < n && windowsFit n B (w' :: ws)

/-- The side condition for fused windows: widths at least two, and `R ± T` below `n`. -/
def fusedFit (n B : Nat) : List Nat → Bool
  | [] => true
  | [w] => 2 ≤ w && B >>> 1 + 2 ^ (w + 1) < n && B < 3 * n
  | w :: w' :: ws => 2 ≤ w && B >>> (w' :: ws).sum + 2 ^ (w + 1) < n && fusedFit n B (w' :: ws)

end NistP
