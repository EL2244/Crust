import NistP.Protocol.ApiExec
import NistP.Scalar.Schedule
/-!
# A public key with its tables

`keyTable` gives the status and the tables of a key, as 64-bit words.
-/
namespace NistP.Api
open NistP.Exec

/-- Columns and teeth of the two comb tables, the words before them and the first of these; limbs of `radix` bits.
A point `(x, y)` is stored as `x scale` and `y scale + offset`, the products taken modulo `p`. -/
structure KeyShape where
  cols : Nat
  teeth0 : Nat
  teeth1 : Nat
  head : Nat
  tag : Nat
  radix : Nat
  words : Nat
  scale : Nat
  offset : Nat

/-- The tags are the bytes "p384key1" and "p521key1". -/
def key384 : KeyShape := ⟨24, 8, 8, 16, 0x3179656b34383370, 64, 6, (params384.p + 1) / 2, (2 ^ 384 - 1 - params384.p) / 2⟩
def key521 : KeyShape := ⟨36, 8, 7, 24, 0x3179656b31323570, 58, 9, 1, 0⟩

/-- `n` digits in radix `2 ^ k`, the lowest first. -/
def digits (k : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 2 ^ k :: digits k n (v / 2 ^ k)

/-- The teeth `first .. first + t - 1` of a comb with `cols` columns: entry `i` is the top tooth plus or minus the others, by the bits of `i`. -/
def comb (cols first t : Nat) : Sched.Table :=
  ⟨2 ^ (cols * (first + (t - 1))), (List.range (t - 1)).map fun u => 2 ^ (cols * (first + u))⟩

variable (c : Params) (k : KeyShape)

def keyEntry : EPoint → List Nat
  | none => []
  | some (x, y) => digits k.radix k.words (x * k.scale % c.p) ++ digits k.radix k.words (y * k.scale % c.p + k.offset)

def keyRows (Q : Nat × Nat) (first t : Nat) : List Nat :=
  (List.range (2 ^ (t - 1))).flatMap fun i => keyEntry c k (c.mul ((comb k.cols first t).entry i).toNat (some Q))

def KeyShape.size : Nat := k.head + 2 * k.words * (2 ^ (k.teeth0 - 1) + 2 ^ (k.teeth1 - 1))

/-- The tag, the coordinates of the point as words, zeros, and the two tables; all zeros if the bytes are no point. -/
def keyTable (Q : Bytes) : Status × List Nat :=
  match decodeXY c Q with
  | none => (.invalid, List.replicate k.size 0)
  | some Q => (.ok, k.tag :: (digits 64 k.words Q.1 ++ digits 64 k.words Q.2 ++ List.replicate (k.head - 1 - 2 * k.words) 0 ++
      (keyRows c k Q 0 k.teeth0 ++ keyRows c k Q k.teeth0 k.teeth1)))

end NistP.Api
