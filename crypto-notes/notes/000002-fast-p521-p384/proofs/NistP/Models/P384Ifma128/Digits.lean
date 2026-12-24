import NistP.Spec.Params
import NistP.Scalar.Recode
import NistP.Scalar.Schedule

/-!
# P-384, IFMA on 128-bit registers: digits

The recodings of the three cores, on natural numbers. This file does not import Mathlib.
-/
namespace NistP.Models.P384Ifma128

/-! ## `[k]P`: 64 signed odd digits of six bits -/

/-- An odd `K` with `k = ±K` modulo `n`, and whether the sign is minus: `k` or `n - k`, and `n + 102` in
place of `n - 102`. -/
def recode (k : Nat) : Nat × Bool := avoid params384.n (params384.n - 102) (makeOdd params384.n k)

/-- The six bits `h` of digit `w`, which is `2 h - 63`. -/
def digitBits (K w : Nat) : Nat := ((K >>> 1 + 2 ^ 383) >>> (6 * w)) % 64

/-- The place of the digit's size in the table of odd multiples. -/
def digitIndex (K w : Nat) : Nat := if 32 ≤ digitBits K w then digitBits K w - 32 else 31 - digitBits K w

/-- Whether the digit is negative. -/
def digitNeg (K w : Nat) : Bool := digitBits K w < 32

/-! ## `[k]G`: signed combs over `H = G / 2` -/

/-- `u = k + offset`: the signs `2 u_i - 1` of `2 ^ i`, `i < 384`, sum to `2 k - n`. -/
def offset : Nat := (2 ^ 384 - 1 - params384.n) / 2

/-- The top tooth of table `m` at bit offset `j`, and the lower teeth. -/
def top (m j : Nat) : Sched.Sel := .bit (48 * m + 40 + j)
def low (m j : Nat) : List Sched.Sel := (List.range 5).map fun t => .bit (48 * m + 8 * t + j)

/-- The two scalars whose last addition would add a point to itself. -/
def exceptional : List Nat :=
  [0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f134156300aeb661f5cfdf629d4a8a34d8686fc4596926449 - offset,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ecbea9cff51499e0a30209d62b575cb2797903ba696d9bb6 - offset]

/-- The large table: the extra tooth adds `10 H` in all. -/
def offsetLarge : Nat := offset - 5

/-- The top tooth of table `m` for the column at bit offset `j` (`2 l` or `2 l + 1` in lane `l`), and the lower teeth. -/
def topLarge (m j : Nat) : Sched.Sel := .bit (if m = 0 then 20 + j else 28 * m + 16 + j)
def lowLarge (m j : Nat) : List Sched.Sel :=
  if m = 0 then (List.range 5).map fun t => .bit (4 * t + j)
  else if m = 1 then (if j % 2 = 1 then .one else .zero) :: (List.range 5).map fun t => .bit (24 + 4 * t + j)
  else (List.range 6).map fun t => .bit (28 * m - 8 + 4 * t + j)

def exceptionalLarge : List Nat :=
  [7880401239278895842455808020028722761015947854093089333588873647138339533406231668553369852264102912866618285550895,
   31521604957115583369823232080114891044063791416372357334358031632489319865707031900845586455888192000687815368391748]

end NistP.Models.P384Ifma128
