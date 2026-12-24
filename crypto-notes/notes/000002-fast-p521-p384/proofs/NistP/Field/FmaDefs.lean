/-!
# Double precision: executable definitions

Rounding to 53 significant bits (to nearest even, and toward zero), on exact rationals and without limits on the
exponent, and the reading of a 64-bit word as a positive normal number of IEEE 754 binary64.
This file imports nothing; the theorems are in `NistP.Field.Fma`.
-/
namespace NistP.Limbs

/-- The integer nearest to `y`, ties to even. -/
def roundEven (y : Rat) : Int :=
  let f := y.floor
  let r := y - f
  if r < 1 / 2 then f else if 1 / 2 < r then f + 1 else if f % 2 = 0 then f else f + 1

/-- `⌊log₂ |x|⌋` for `x ≠ 0`. -/
def ilog2 (x : Rat) : Int :=
  let d : Int := (x.num.natAbs.log2 : Int) - (x.den.log2 : Int)
  if (2 : Rat) ^ d * x.den ≤ x.num.natAbs then d else d - 1

/-- Round to nearest, ties to even, at 53 bits. -/
def rne (x : Rat) : Rat :=
  if x = 0 then 0 else
    let u : Rat := (2 : Rat) ^ (ilog2 x - 52)
    roundEven (x / u) * u

/-- Truncation of a non-negative number to 53 bits. -/
def truncPos (x : Rat) : Rat :=
  let u : Rat := (2 : Rat) ^ (ilog2 x - 52)
  ((x / u).floor : Int) * u

/-- Round toward zero at 53 bits. -/
def rtz (x : Rat) : Rat := if x < 0 then -truncPos (-x) else truncPos x

/-- The value of a word with sign bit 0 and biased exponent from 1 to 2046. -/
def decodeNormal (w : Nat) : Rat :=
  ((2 ^ 52 + w % 2 ^ 52 : Nat) : Rat) * (2 : Rat) ^ (((w / 2 ^ 52 : Nat) : Int) - 1075)

/-- One link of a chain of fused multiply-adds. `P` is the exact product of the two factors, `H`
the running high part, `L` the running low part:
`H' = fma(a, b, H)`, `s = H - H'`, `l = fma(a, b, s)`, `L' = L + l`, each rounded once. The numbers are rationals, except
in `NistP.Field.FmaRange`, where they also record what was rounded. -/
def fmaLink {α : Type} [Add α] [Sub α] (rnd : α → α) (HL : α × α) (P : α) : α × α :=
  let H' := rnd (P + HL.1)
  (H', rnd (HL.2 + rnd (P + rnd (HL.1 - H'))))

/-- A column of products, chained. -/
def fmaChain {α : Type} [Add α] [Sub α] (rnd : α → α) (H L : α) (Ps : List α) : α × α :=
  Ps.foldl (fmaLink rnd) (H, L)

/-! ## P-384 in eight limbs of 48 bits: the integer end of a multiplication in double-precision floating point

The sixteen columns `t 0 .. t 15` (weights `2^(48 i)`) are integers. With `x = 2^48`,
`x^8 ≡ (1 - 2^32) + (1 + 2^32) x²`, and `2^32 h = up h + x · down h` keeps every term small. -/

/-- The part of `2^32 h` below `2^48` (a byte shuffle). -/
def up32 (h : Int) : Int := h % 2 ^ 16 * 2 ^ 32
/-- The part of `2^32 h` that goes to the next limb (a shift). -/
def down16 (h : Int) : Int := h / 2 ^ 16

/-- Columns 8 to 15 after what columns 13 (its high part), 14 and 15 send to slots 8, 9 and 10. -/
def dblUpper384 (t : Nat → Int) (i : Nat) : Int :=
  if i = 8 then t 8 + (t 14 + (up32 (t 14) + down16 (t 13)) - down16 (t 15))
  else if i = 9 then t 9 + (t 15 + (up32 (t 15) + down16 (t 14)))
  else if i = 10 then t 10 + down16 (t 15) else t i

/-- The eight sums before the carry. -/
def dblPre384 (t : Nat → Int) (j : Nat) : Int :=
  let h := dblUpper384 t
  let w := fun i => up32 (h i) + if i = 8 then 0 else down16 (h (i - 1))
  t j + (h (j + 8) - w (j + 8)) + if 2 ≤ j then h (j + 6) + w (j + 6) else 0

/-- One parallel carry to centred limbs; the top carry is folded into limbs 0 and 2. -/
def dblCarry384 (s : Nat → Int) (j : Nat) : Int :=
  let c := fun i => (s i + 2 ^ 47) / 2 ^ 48
  (s j + 2 ^ 47) % 2 ^ 48 - 2 ^ 47 +
    if j = 0 then c 7 - 2 ^ 32 * c 7 else if j = 2 then c 1 + (c 7 + 2 ^ 32 * c 7) else c (j - 1)

end NistP.Limbs
