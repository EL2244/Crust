import NistP.Field.Defs

/-!
# Whole products on 52-bit multipliers, carry chains side by side, ten limbs (Lean core only)
-/
namespace NistP.Limbs

/-- Natural limbs as integer limbs. -/
def up (a : Nat → Nat) : Nat → Int := fun i => (a i : Int)

/-- The sum of the low halves that belong to column `k` of a mixed-radix product; the factor 2 of
a wrapped term is in the left operand. -/
def ifmaLo (N L : Nat) (a b : Nat → Nat) (k : Nat) : Int :=
  sumTo L fun i => (lo52 ((mixWrap N L i ((k + L - i) % L)).toNat * a i) (b ((k + L - i) % L)) : Nat)

/-- The sum of the high halves of the same products. -/
def ifmaHi (N L : Nat) (a b : Nat → Nat) (k : Nat) : Int :=
  sumTo L fun i => (hi52 ((mixWrap N L i ((k + L - i) % L)).toNat * a i) (b ((k + L - i) % L)) : Nat)

/-- Column `k`: its low halves, and the high halves of the limb below, which stand `52 - w` bits
above the column's unit. -/
def ifmaCol (N L : Nat) (a b : Nat → Nat) (k : Nat) : Int :=
  let j := if k = 0 then L - 1 else k - 1
  ifmaLo N L a b k + ifmaHi N L a b j * 2 ^ (52 - mixWidth N L j)

/-- A bound of `ifmaCol` from bounds `C` of the plain columns. -/
def ifmaColHi (N L : Nat) (C : Nat → Int) (k : Nat) : Int :=
  let j := if k = 0 then L - 1 else k - 1
  L * (2 ^ 52 - 1) + C j / 2 ^ 52 * 2 ^ (52 - mixWidth N L j)

/-- Low and high halves of the schoolbook columns. -/
def schoolLo (L : Nat) (a b : Nat → Nat) (k : Nat) : Int :=
  sumTo L fun i => if i ≤ k ∧ k - i < L then (lo52 (a i) (b (k - i)) : Nat) else 0

def schoolHi (L : Nat) (a b : Nat → Nat) (k : Nat) : Int :=
  sumTo L fun i => if i ≤ k ∧ k - i < L then (hi52 (a i) (b (k - i)) : Nat) else 0

/-- Column `k` of `2 L` of the plain product in radix `2^w`, `w ≤ 52`. -/
def schoolCol (w L : Nat) (a b : Nat → Nat) (k : Nat) : Int :=
  schoolLo L a b k + if k = 0 then 0 else schoolHi L a b (k - 1) * 2 ^ (52 - w)

/-- Ten limbs of 52 bits, elements held as halves: column `k` of `2 u v` modulo `2^521 - 1` is twice
the column that does not wrap plus the one that does. -/
def tenCol (u v : Nat → Nat) (k : Nat) : Int := 2 * schoolCol 52 10 u v k + schoolCol 52 10 u v (k + 10)

/-- The widths of ten limbs that cover 521 bits. -/
def tenWidth (i : Nat) : Nat := if i = 9 then 53 else 52

/-- Exact normalisation of ten signed columns: a first full carry chain, started from the top column's own
quotient, finds the quotient by `2^521`; a second one, started from it, gives the digits. -/
def tenNorm (x : Nat → Int) : Nat → Int :=
  ripple tenWidth x (rippleIn tenWidth x (x 9 / 2 ^ 53) 10)

/-- Normalisation of ten unsigned columns to nine digits and a limb with a top digit. -/
def tenTidy (x : Nat → Int) (i : Nat) : Int :=
  if i = 9 then x 9 % 2 ^ 53 + rippleIn (fun _ => 52) x (x 9 / 2 ^ 53) 9
  else ripple (fun _ => 52) x (x 9 / 2 ^ 53) i

/-- Carries in chains of `n` limbs side by side; a chain's last carry goes into the next chain's first
two limbs, the top one into limbs 0 and 1. -/
def chainCarry (n L : Nat) (w : Nat → Nat) (x : Nat → Int) (i : Nat) : Int :=
  let cin := fun j => rippleIn (fun t => w (j / n * n + t)) (fun t => x (j / n * n + t)) 0 (j % n)
  let low := fun j => (x j + cin j) % 2 ^ w j
  let cout := fun j => (x j + cin j) / 2 ^ w j
  let t := fun k => low k + cout ((k + L - 1) % L)
  if i % n = 0 then t i % 2 ^ w i
  else if i % n = 1 then low i + t (i - 1) / 2 ^ w (i - 1) else low i

/-- Every column cut in three pieces of a uniform radix, for limbs `k`, `k + 1`, `k + 2`. -/
def threePiece (c : Int) (L w : Nat) (x : Nat → Int) (k : Nat) : Int :=
  let mid := fun j => x j / 2 ^ w % 2 ^ w
  let top := fun j => x j / 2 ^ w / 2 ^ w
  x k % 2 ^ w + (if k = 0 then c * mid (L - 1) else mid (k - 1))
    + (if k = 0 then c * top (L - 2) else if k = 1 then c * top (L - 1) else top (k - 2))

/-- Carrying a product made of half limbs (`h` bits): `E`, `X`, `O` are the columns of low times low,
of the cross terms and of high times high. One carry. -/
def halvesClose (N L h : Nat) (E X O : Nat → Int) (k : Nat) : Int :=
  let w := mixWidth N L
  let prev := fun j => if j = 0 then L - 1 else j - 1
  let t := fun j => E j + X j % 2 ^ (w j - h) * 2 ^ h + O (prev j) * 2 ^ (2 * h - w (prev j))
  t k % 2 ^ w k + t (prev k) / 2 ^ w (prev k) + X (prev k) / 2 ^ (w (prev k) - h)

/-- Nine limbs of 58 bits on their way to canonical words: the top limb's excess goes to limb 0, one
ripple follows, and the top limb keeps the last carry. -/
def tidy9 (x : Nat → Int) (i : Nat) : Int :=
  if i = 8 then x 8 % 2 ^ 57 + rippleIn (fun _ => 58) x (x 8 / 2 ^ 57) 8
  else ripple (fun _ => 58) x (x 8 / 2 ^ 57) i

/-- Nine limbs at `58 i` that don't overlap, packed into 64-bit words. -/
def pack9 (y : Nat → Int) (i : Nat) : Int :=
  if i = 8 then y 8 / 2 ^ 48 else (y i / 2 ^ (6 * i) + y (i + 1) * 2 ^ (58 - 6 * i)) % 2 ^ 64

/-- Eleven limbs in twelve slots: the window of four limbs `x, x - 1, x - 2, x - 3`, where a limb
below 0 is twice the limb eleven slots higher. -/
def window11 {V : Type} [HMul Int V V] (a : Nat → V) (x : Int) (l : Nat) : V :=
  if 0 ≤ x - l then a (x - l).toNat else (2 : Int) * a (x - l + 11).toNat

/-- Lane `l` of vector `v` holds column `10 - 4 v - l`: broadcast limbs times windows. -/
def laneMul11 {V P : Type} [HMul Int V V] [HMul V V P] [Add P] [OfNat P 0] (a b : Nat → V) (v l : Nat) : P :=
  sumTo 11 fun f => b f * window11 a (10 - 4 * v - f) l

/-- Halving modulo `2^N - 1` is a rotation: each limb is shifted and takes the next limb's low bit. -/
def mixHalf (L : Nat) (w : Nat → Nat) (x : Nat → Int) (i : Nat) : Int :=
  x i / 2 + x ((i + 1) % L) % 2 * 2 ^ (w i - 1)

end NistP.Limbs
