/-!
# Selection and table lookup by masks (definitions)

A mask is a word of all ones or all zeros.  A table lookup reads every entry of the table and keeps the
wanted one by masks.  The theorems are in `TableLookup` and `TableFolded`; they say which value comes out, and
nothing about time or memory accesses.
-/
namespace NistP

/-- All ones for `true`, zero for `false`. -/
def maskOf (w : Nat) (b : Bool) : BitVec w := if b then BitVec.allOnes w else 0#w

/-- 1 if `x` is zero, else 0: `((x | -x) >> 63) ^ 1`. -/
def isZeroBit (x : BitVec 64) : BitVec 64 := ((x ||| -x) >>> 63) ^^^ 1#64

/-- The mask "`x` is zero" as `((x | -x) >> 63) - 1`. -/
def isZeroMask (x : BitVec 64) : BitVec 64 := ((x ||| -x) >>> 63) - 1#64

/-- The mask "`a = b`" as `((a ^ b) - 1) >> 63` with an arithmetic shift, for `a ^ b < 2 ^ 63`. -/
def eqMask (a b : BitVec 64) : BitVec 64 := ((a ^^^ b) - 1#64).sshiftRight 63

universe u
variable {w : Nat} {α : Sort u}

/-- `b` where the mask is set, `a` where it is not: `a ^ (m & (a ^ b))`. -/
def selectXor (a b m : BitVec w) : BitVec w := a ^^^ (m &&& (a ^^^ b))

/-- The same as `(a & ~m) | (b & m)`. -/
def selectOr (a b m : BitVec w) : BitVec w := (a &&& ~~~m) ||| (b &&& m)

/-- `-x` where the mask is set: `(x ^ m) - m`. -/
def condNeg (x m : BitVec w) : BitVec w := (x ^^^ m) - m

/-- The scan `acc |= mask j & entry j` over the entries from number `j` on. -/
def scanOr (mask : Nat → BitVec w) : Nat → BitVec w → List (BitVec w) → BitVec w
  | _, acc, [] => acc
  | j, acc, t :: ts => scanOr mask (j + 1) (acc ||| (mask j &&& t)) ts

/-- The scan `acc = select acc (entry j) (mask j)` (a blend, or a move under a mask register). -/
def scanSel (mask : Nat → BitVec w) : Nat → BitVec w → List (BitVec w) → BitVec w
  | _, acc, [] => acc
  | j, acc, t :: ts => scanSel mask (j + 1) (selectXor acc t (mask j)) ts

/-- `scanOr` on entries of several words. -/
def scanOrWords (mask : Nat → BitVec w) : Nat → List (BitVec w) → List (List (BitVec w)) →
    List (BitVec w)
  | _, acc, [] => acc
  | j, acc, t :: ts =>
    scanOrWords mask (j + 1) (List.zipWith (fun a x => a ||| (mask j &&& x)) acc t) ts

/-- `scanSel` on entries of several words. -/
def scanSelWords (mask : Nat → BitVec w) : Nat → List (BitVec w) → List (List (BitVec w)) →
    List (BitVec w)
  | _, acc, [] => acc
  | j, acc, t :: ts =>
    scanSelWords mask (j + 1) (List.zipWith (fun a x => selectXor a x (mask j)) acc t) ts

/-- The table lookup of entry `i` in a table whose entries have `len` words of 64 bits. -/
def lookup (len : Nat) (table : List (List (BitVec 64))) (i : BitVec 64) : List (BitVec 64) :=
  scanOrWords (fun j => eqMask (BitVec.ofNat 64 j) i) 0 (List.replicate len 0#64) table

/-- One byte of a byte shuffle (`pshufb`): zero if the top bit of the choice byte is set, otherwise
the byte of `plane` that its low four bits name. -/
def shuffleByte (plane : Nat → BitVec 8) (c : BitVec 8) : BitVec 8 :=
  if c.msb then 0#8 else plane (c.toNat % 16)

/-- The choice byte for entry `i` in group `g` of sixteen entries: `(i ^ 16 g) + 0x70`. -/
def shuffleCtl (i g : Nat) : BitVec 8 := (BitVec.ofNat 8 i ^^^ BitVec.ofNat 8 (16 * g)) + 0x70#8

/-- One byte of entry `i` of a table cut into planes of bytes: `tab j` is that byte of entry `j`, and each
of the `G` groups of sixteen entries is shuffled once. -/
def shuffleLookup (tab : Nat → BitVec 8) (i : Nat) : Nat → BitVec 8
  | 0 => 0#8
  | G + 1 => shuffleLookup tab i G ||| shuffleByte (fun j => tab (16 * G + j)) (shuffleCtl i G)

/-- One pass of folding a table: entry `x` with bit `j` set becomes its exclusive or with entry `x - 2 ^ j`. -/
def foldPass (j : Nat) (t : Nat → BitVec w) : Nat → BitVec w :=
  fun x => if x.testBit j then t x ^^^ t (x - 2 ^ j) else t x

/-- The table after the passes `0 .. b - 1`.  (For `x < 2 ^ b`, entry `x` is then the exclusive or of the
entries whose numbers have their bits among those of `x`; the theorems use only the passes.) -/
def folded (t : Nat → BitVec w) : Nat → Nat → BitVec w
  | 0 => t
  | b + 1 => foldPass b (folded t b)

/-- The table lookup in a folded table, with one mask for each bit of the index:
`t 0 ^ (m 0 & t 1) ^ (m 1 & (t 2 ^ (m 0 & t 3))) ..`.  Every entry is read, and no comparison is made. -/
def selectFolded (m : Nat → BitVec w) (t : Nat → BitVec w) (base : Nat) : Nat → BitVec w
  | 0 => t base
  | j + 1 => selectFolded m t base j ^^^ (m j &&& selectFolded m t (base + 2 ^ j) j)

/-- A permutation of one register of `L` lanes (`vpermd`, `vpermq`): lane `i % L` of `r`. -/
def permute (L : Nat) (r : Nat → α) (i : Nat) : α := r (i % L)

/-- A permutation of two registers (`vpermi2q`, `vpermt2q`): the next bit of the index chooses the register. -/
def permute2 (L : Nat) (r₀ r₁ : Nat → α) (i : Nat) : α :=
  if i / L % 2 = 1 then r₁ (i % L) else r₀ (i % L)

/-- Two permutations of one register each, and a blend under the mask of the next bit of the index. -/
def permuteBlend (L : Nat) (r₀ r₁ : Nat → BitVec w) (i : Nat) : BitVec w :=
  selectOr (permute L r₀ i) (permute L r₁ i) (maskOf w (i / L % 2 = 1))

/-- Two permutations of two registers each, and a blend under the mask of the next bit of the index. -/
def permute4 (L : Nat) (r₀ r₁ r₂ r₃ : Nat → BitVec w) (i : Nat) : BitVec w :=
  selectOr (permute2 L r₀ r₁ i) (permute2 L r₂ r₃ i) (maskOf w (i / (2 * L) % 2 = 1))

/-- Register `g` of a table that is held in registers of `L` lanes. -/
def tableReg (L : Nat) (tab : Nat → α) (g : Nat) : Nat → α := fun l => tab (L * g + l)

end NistP
