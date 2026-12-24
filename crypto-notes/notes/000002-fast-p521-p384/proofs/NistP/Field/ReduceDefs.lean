import NistP.Field.Defs

/-!
# Reduction: executable definitions

Word-level chains on lists of 64-bit words (least significant first) and the value-level steps of
the reductions modulo `p` and `n`. Lean core only; the theorems are in `Canon`, `Fold`,
`Reduce521`, `Reduce384`, `Reduce384Words`, `Reduce384Limbs`, `ReduceN`, `Montgomery`, `ReduceMore`
and `Rows`.
-/
namespace NistP.Limbs

/-! ## Words -/

abbrev Word := BitVec 64

/-- The number that a list of words stands for. -/
def wval : List Word → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * wval xs

/-- `x` as `k` words (its low `64 k` bits). -/
def toWords : Nat → Nat → List Word
  | 0, _ => []
  | k + 1, x => BitVec.ofNat 64 x :: toWords k (x / 2 ^ 64)

/-- Add with carry. -/
def adc (a b : Word) (c : Bool) : Word × Bool :=
  (BitVec.ofNat 64 (a.toNat + b.toNat + c.toNat), decide (2 ^ 64 ≤ a.toNat + b.toNat + c.toNat))

/-- Subtract with borrow. -/
def sbb (a b : Word) (c : Bool) : Word × Bool :=
  (BitVec.ofNat 64 (2 ^ 64 + a.toNat - b.toNat - c.toNat), decide (a.toNat < b.toNat + c.toNat))

/-- `acc + a b + c` as a low and a high word. -/
def mac (acc a b c : Word) : Word × Word :=
  let t := acc.toNat + a.toNat * b.toNat + c.toNat
  (BitVec.ofNat 64 t, BitVec.ofNat 64 (t / 2 ^ 64))

/-- A chain of additions with carry. -/
def addW : List Word → List Word → Bool → List Word × Bool
  | a :: as, b :: bs, c =>
    let r := adc a b c
    let s := addW as bs r.2
    (r.1 :: s.1, s.2)
  | _, _, c => ([], c)

/-- A chain of subtractions with borrow. -/
def subW : List Word → List Word → Bool → List Word × Bool
  | a :: as, b :: bs, c =>
    let r := sbb a b c
    let s := subW as bs r.2
    (r.1 :: s.1, s.2)
  | _, _, c => ([], c)

/-- All ones for `true`, zero for `false`: the negative of the bit. -/
def maskOf (c : Bool) : Word := -(BitVec.ofNat 64 c.toNat)

/-- `b` under an all-ones mask, `a` under a zero mask. -/
def sel (m a b : Word) : Word := a ^^^ (m &&& (a ^^^ b))

/-- `sel` word by word. -/
def selW (m : Word) (a b : List Word) : List Word := List.zipWith (sel m) a b

/-- Every word masked. -/
def andW (m : Word) (a : List Word) : List Word := a.map (· &&& m)

/-- 1 if `x` is not zero, else 0. -/
def nonzeroBit (x : Word) : Word := (x ||| -x) >>> 63

/-- All ones if `x` is zero, else zero. -/
def maskZero (x : Word) : Word := -(nonzeroBit x ^^^ 1)

/-- The bitwise or of all words. -/
def orAll : List Word → Word
  | [] => 0
  | x :: xs => x ||| orAll xs

/-- All ones if all words are zero. -/
def isZeroW (a : List Word) : Word := maskZero (orAll a)

/-- All ones if the two lists are equal. -/
def eqW (a b : List Word) : Word := isZeroW (List.zipWith (· ^^^ ·) a b)

/-- Comparison by the borrow of a subtraction. -/
def ltW (a b : List Word) : Bool := (subW a b false).2

/-- `x + c 2^(64 k)`, less `m` if that is not negative. -/
def reduceOnce (x : List Word) (c : Bool) (m : List Word) : List Word :=
  let d := subW x m false
  selW (maskOf (d.2 && !c)) d.1 x

/-- The sum, less `m` if that is not negative. -/
def addMod (a b m : List Word) : List Word :=
  let s := addW a b false
  reduceOnce s.1 s.2 m

/-- The difference, with `m` added back under the mask of the borrow. -/
def subMod (a b m : List Word) : List Word :=
  let d := subW a b false
  (addW d.1 (andW (maskOf d.2) m) false).1

/-- Zero less `a`, modulo `m`. -/
def negMod (a m : List Word) : List Word := subMod (a.map fun _ => 0) a m

/-- One row of a product: `acc + v a + c`, one word longer than `a` and `acc`. -/
def mulRow (v : Word) : List Word → List Word → Word → List Word
  | r :: rs, a :: as, c =>
    let t := mac r a v c
    t.1 :: mulRow v rs as t.2
  | _, _, c => [c]

/-- The schoolbook product by rows: `acc + a b`, where `acc` is as long as `a`. -/
def mulW (a : List Word) : List Word → List Word → List Word
  | acc, [] => acc
  | acc, v :: vs =>
    match mulRow v acc a 0 with
    | [] => []
    | r :: rs => r :: mulW a rs vs

/-- A row added into an accumulator of fixed length: what passes its end is dropped, and behind the
end of `a` the carry runs on. -/
def mulRowIn (v : Word) : List Word → List Word → Word → List Word
  | [], _, _ => []
  | r :: rs, a, c =>
    let t := mac r (a.headD 0) v c
    t.1 :: mulRowIn v rs a.tail t.2

/-- `acc + a b` in as many words as `acc` has. -/
def mulAddW (a : List Word) : List Word → List Word → List Word
  | acc, [] => acc
  | acc, v :: vs =>
    match mulRowIn v acc a 0 with
    | [] => []
    | r :: rs => r :: mulAddW a rs vs

/-- The low word of `(lo + 2^64 hi) >> s`, `0 < s < 64`. -/
def shrd (lo hi : Word) (s : Nat) : Word := (lo >>> s) ||| (hi <<< (64 - s))

/-- The whole number shifted right by `s` bits, one word shorter. -/
def shrW (s : Nat) : List Word → List Word
  | x :: y :: l => shrd x y s :: shrW s (y :: l)
  | _ => []

/-- Half of `a` modulo an odd `m`: `m` is added under the mask of the lowest bit. -/
def halfW (a m : List Word) : List Word :=
  let s := addW a (andW (maskOf ((a.getD 0 0).getLsbD 0)) m) false
  shrW 1 (s.1 ++ [BitVec.ofNat 64 s.2.toNat])

/-! ## Folding, for a modulus `2^k - c` -/

/-- `x = lo + 2^k hi` goes to `lo + c hi`. -/
def fold (k c x : Nat) : Nat := x % 2 ^ k + c * (x / 2 ^ k)

/-- If `x ≤ X` then `fold k c x ≤ foldBound k c X`. -/
def foldBound (k c X : Nat) : Nat := 2 ^ k - 1 + c * (X / 2 ^ k)

/-- From `[0, 2 m)` to `[0, m)` for `m = 2^k - c`: `v ≥ m` exactly if `v + c` reaches `2^k`. -/
def canonAdd (k c v : Nat) : Nat :=
  let t := v + c
  if t / 2 ^ k = 0 then v else t % 2 ^ k

/-- Half of `x` modulo an odd `m`. -/
def halfMod (m x : Nat) : Nat := (x + (x % 2) * m) / 2

/-! ## P-521 -/

/-- The canonical value modulo `2^N - 1` of an `x` whose fold is below twice the modulus: the part above
bit `N` and one more are added; if that reaches bit `N` the bit is dropped, else the one is taken off. -/
def mersCanon (N x : Nat) : Nat :=
  let y := x % 2 ^ N + (x / 2 ^ N + 1)
  y % 2 ^ N - (1 - y / 2 ^ N)

/-- Half of `x < 2^N` modulo `2^N - 1`: a rotation by one bit. -/
def mersHalf (N x : Nat) : Nat := x / 2 + (x % 2) * 2 ^ (N - 1)

/-- Limbs `s` bits apart put together by shifts and bitwise or. -/
def packOr (s : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x ||| (packOr s xs <<< s)

/-- Nine limbs of 58 bits to the canonical number: the even and the odd limbs, 116 bits apart, are
packed separately and added. -/
def canon58 (l0 l1 l2 l3 l4 l5 l6 l7 l8 : Nat) : Nat :=
  mersCanon 521 (packOr 116 [l0, l2, l4, l6, l8] + packOr 116 [l1, l3, l5, l7] <<< 58)

/-! ## P-384 -/

/-- `2^384 - p`. -/
def delta384 : Nat := 2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1

/-- The first fold of a product: what stands from word 9 on goes into words 3 to 8. -/
def fold384hi (x : Nat) : Nat := fold 576 (2 ^ 192 * delta384) x

/-- The second fold: what stands from word 6 on goes into words 0 to 5. -/
def fold384lo (x : Nat) : Nat := fold 384 delta384 x

/-- The one correction after the folds of a sum to which `2^384` had been added, so that `s` is the
value plus `delta`: with a carry the six words are the result, without one `p` is added modulo
`2^384`. -/
def finish384 (s : Nat) : Nat :=
  if s / 2 ^ 384 = 0 then (s + (2 ^ 384 - delta384)) % 2 ^ 384 else s % 2 ^ 384

/-- The same for the negative: `p` minus the residue, a number in `[1, p]`. -/
def finishNeg384 (s : Nat) : Nat :=
  if s / 2 ^ 384 = 0 then (2 ^ 384 - s) % 2 ^ 384 else (2 ^ 384 - delta384) - s % 2 ^ 384

/-- Both folds; `k 2^384` is added between them. -/
def fold384 (x k : Nat) : Nat := fold384lo (fold384hi x + 2 ^ 384 * k)

/-- The whole reduction of a product or a sum of products. -/
def reduce384 (x : Nat) : Nat := finish384 (fold384 x 1)

/-- The words of `p`, made from a mask: `p` for all ones, 0 for zero. -/
def pWhere384 (m : Word) : List Word := [m &&& 0xffffffff, m <<< 32, m + m, m, m, m]

/-- The low word of `(lo + 2^64 hi) >> 32`. -/
def shrd32 (lo hi : Word) : Word := (lo >>> 32) ||| (hi <<< 32)

/-- `l + x delta` for six words `l` and four words `x`, but with `extra` in place of `x3` in the term
of weight 1 of `delta`. It uses `x delta = x + 2^128 x + 2^64 e - e` with `e = 2^32 x`. -/
def timesDelta (l0 l1 l2 l3 l4 l5 x0 x1 x2 x3 extra : Word) : List Word × Bool :=
  let t0 := adc l0 x0 false
  let t1 := adc l1 x1 t0.2
  let t2 := adc l2 x2 t1.2
  let t3 := adc l3 x1 t2.2
  let t4 := adc l4 x2 t3.2
  let g := adc x3 0 t4.2
  let u0 := sbb t0.1 (x0 <<< 32) false
  let u1 := sbb (x0 <<< 32) (shrd32 x0 x1) u0.2
  let u2 := sbb (shrd32 x0 x1) (shrd32 x1 x2) u1.2
  let u3 := sbb (shrd32 x1 x2) (shrd32 x2 x3) u2.2
  let u4 := sbb (shrd32 x2 x3) 0 u3.2
  let v2 := adc u2.1 x0 false
  let v3 := adc u3.1 extra v2.2
  let v4 := adc u4.1 0 v3.2
  let s1 := adc t1.1 u1.1 false
  let s2 := adc t2.1 v2.1 s1.2
  let s3 := adc t3.1 v3.1 s2.2
  let s4 := adc t4.1 v4.1 s3.2
  let s5 := adc l5 g.1 s4.2
  ([u0.1, s1.1, s2.1, s3.1, s4.1, s5.1], s5.2)

/-- Both folds on words: twelve words `w`, a small thirteenth `h`, and `b = h + k`. -/
def fold384W (w : List Word) (h b : Word) : List Word × Bool :=
  let i := fun (l : List Word) (k : Nat) => l.getD k 0
  let t := timesDelta (i w 3) (i w 4) (i w 5) (i w 6) (i w 7) (i w 8) (i w 9) (i w 10) (i w 11) h b
  let top := BitVec.ofNat 64 t.2.toNat
  timesDelta (i w 0) (i w 1) (i w 2) (i t.1 0) (i t.1 1) (i t.1 2) (i t.1 3) (i t.1 4) (i t.1 5) top top

/-- Both folds and the correction, an addition of `p` under the mask of the missing carry. -/
def reduce384W (w : List Word) (h b : Word) : List Word :=
  let r := fold384W w h b
  (addW r.1 (pWhere384 (~~~ maskOf r.2)) false).1

/-- Both folds, subtracted from `p` under the mask of the carry: `p` minus the residue. -/
def reduceNeg384W (w : List Word) (h b : Word) : List Word :=
  let r := fold384W w h b
  (subW (pWhere384 (maskOf r.2)) r.1 false).1

/-- The sum of any six words and a number up to `p`: `p` is subtracted if there is a carry. -/
def addLazy384 (a b : List Word) : List Word :=
  let s := addW a b false
  (subW s.1 (pWhere384 (maskOf s.2)) false).1

/-- `p - a` under the mask, as the complement of `a` less `delta - 1`. -/
def cneg384 (a : List Word) (m : Word) : List Word :=
  (subW (a.map (· ^^^ m)) [m <<< 32, m >>> 32, m &&& 1, 0, 0, 0] false).1

/-- `2^32 d = splitLo d + 2^48 splitHi d`. -/
def splitLo (d : Int) : Int := 2 ^ 32 * (d % 2 ^ 16)
def splitHi (d : Int) : Int := d / 2 ^ 16

/-- The shortened fold and carry for limbs of 48 bits: of `c + 2^32 d`, which is never formed,
the limb that stays and the carry that goes on. -/
def shortLimb (c d : Int) : Int := c % 2 ^ 32 + 2 ^ 32 * ((c / 2 ^ 32 + d) % 2 ^ 16)
def shortCarry (c d : Int) : Int := (c / 2 ^ 32 + d) / 2 ^ 16

/-- Sixteen columns `s` in radix `x = 2^48`: what stands at `x^(8 + k)`, after columns 14 and 15
and the carry out of column 7 have been folded into the first three. -/
def upper48 (s : Nat → Int) : Nat → Int
  | 0 => s 8 + s 14 + splitLo (s 14) + shortCarry (s 7 + s 15 + s 13) (s 13 - s 15)
  | 1 => s 9 + s 15 + splitLo (s 15) + splitHi (s 14)
  | 2 => s 10 + splitHi (s 15)
  | k => s (8 + k)

/-- After the fold, column `k` is `foldC48 + 2^32 foldD48`. -/
def foldC48 (s : Nat → Int) (k : Nat) : Int :=
  s k + upper48 s k + if k < 2 then 0 else upper48 s (k - 2)
def foldD48 (s : Nat → Int) (k : Nat) : Int :=
  (if k < 2 then 0 else upper48 s (k - 2)) - upper48 s k

/-- Fold and carry in one step: limb `k` of eight. -/
def foldCarry48 (s : Nat → Int) (k : Nat) : Int :=
  shortLimb (foldC48 s k) (foldD48 s k)
    + if k = 0 then 0 else shortCarry (foldC48 s (k - 1)) (foldD48 s (k - 1))

/-- `4 p` less `2^40` in every limb, in limbs near `2^50`; zero from column 8 on. -/
def start48 (k : Nat) : Int :=
  if k < 8 then 4 * (2 ^ 48 - 1) - 2 ^ 40 + (if k = 0 then 2 ^ 34 else 0)
    - (if k = 2 then 2 ^ 34 + 4 else 0) else 0

/-- The reduction of columns to limbs that are not negative: `start48` before, `2^40` after. -/
def close48 (s : Nat → Int) (k : Nat) : Int := foldCarry48 (fun j => s j + start48 j) k + 2 ^ 40

/-! ## The group orders -/

/-- `2^521 - n` for P-521, 259 bits. -/
def deltaN521 : Nat := 0x5ae79787c40d069948033feb708f65a2fc44a36477663b851449048e16ec79bf7
/-- `2^384 - n` for P-384, 190 bits. -/
def deltaN384 : Nat := 0x389cb27e0bc8d220a7e5f24db74f58851313e695333ad68d

/-- One fold and `canonAdd`: for values below `2^783`, such as 66 bytes. -/
def reduceN521one (x : Nat) : Nat := canonAdd 521 deltaN521 (fold 521 deltaN521 x)
/-- Two folds: for values below `2^1045`, such as 98 bytes and products of scalars. -/
def reduceN521two (x : Nat) : Nat := reduceN521one (fold 521 deltaN521 x)
/-- Three folds: for values of 18 words, such as 132 bytes. -/
def reduceN521three (x : Nat) : Nat := reduceN521two (fold 521 deltaN521 x)

/-- The end of the reduction for P-384: the carry over six words is folded by a masked addition,
then `n` is subtracted if that is possible. -/
def finishN384 (x : Nat) : Nat :=
  let y := (x % 2 ^ 384 + (x / 2 ^ 384) * deltaN384) % 2 ^ 384
  if y < 2 ^ 384 - deltaN384 then y else y - (2 ^ 384 - deltaN384)
/-- Two folds and the end: for values below `2^772`, such as twelve words. -/
def reduceN384 (x : Nat) : Nat := finishN384 (fold 384 deltaN384 (fold 384 deltaN384 x))

/-- Barrett's estimate of `x / m` with `mu = 2^(a + b) / m`. -/
def barrettQ (a b m x : Nat) : Nat := (x / 2 ^ a) * (2 ^ (a + b) / m) / 2 ^ b

/-! ## Montgomery reduction -/

/-- One step in radix `B`, with `m' m = -1` modulo `B`. -/
def redcStep (B m m' t : Nat) : Nat := (t + (t % B * m' % B) * m) / B

/-- `k` steps. -/
def redc (B m m' : Nat) : Nat → Nat → Nat
  | 0, t => t
  | k + 1, t => redc B m m' k (redcStep B m m' t)

/-- The interleaved product: a row `a bᵢ` is added, then one step is made. -/
def montMul (B m m' a : Nat) : List Nat → Nat → Nat
  | [], t => t
  | b :: bs, t => montMul B m m' a bs (redcStep B m m' (t + a * b))

end NistP.Limbs
