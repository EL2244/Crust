import NistP.Protocol.ApiExec

/-!
# Further functions, from bytes to bytes

Specifications, in the manner of `NistP.Protocol.ApiExec`, of the functions that do eight operations
at once, of those that take a prepared point, and of the three functions for batches.
Verification with a guess of an even `y` has the specification `ecdsaVerify`; `schnorrCheck` is in
`NistP.Protocol.SchnorrCheckExec`. This file needs no library beyond Lean's core; the theorems are in
`NistP.Protocol.ApiEight`, `NistP.Protocol.VartimeApi` and `NistP.Protocol.BatchApi`.
-/
namespace NistP.Api
open NistP.Exec
variable (c : Params)

/-- Element `i` of an array whose elements have `len` bytes. -/
def lane (len i : Nat) (b : Bytes) : Bytes := (b.drop (len * i)).take len

/-! ## Eight operations at once

In C the arrays have `8 L` bytes for numbers and `16 L` for points and signatures. -/

/-- Two bits for each status, the first one lowest. -/
def packStatus : List Status → Nat
  | [] => 0
  | s :: r => s.code + 4 * packStatus r

/-- Eight independent results: the packed statuses, and the outputs one after another. -/
def eight (f : Nat → Status × Bytes) : Nat × Bytes :=
  (packStatus ((List.range 8).map fun i => (f i).1), ((List.range 8).map fun i => (f i).2).flatten)

def mulBaseX8 (k : Bytes) : Nat × Bytes := eight fun i => mulBase c (lane c.bytes i k)

def mulX8 (k P : Bytes) : Nat × Bytes :=
  eight fun i => mul c (lane c.bytes i k) (lane (2 * c.bytes) i P)

def ecdhX8 (k P : Bytes) : Nat × Bytes :=
  eight fun i => ecdh c (lane c.bytes i k) (lane (2 * c.bytes) i P)

def ecdsaSignX8 (d k e : Bytes) : Nat × Bytes :=
  eight fun i => ecdsaSign c (lane c.bytes i d) (lane c.bytes i k) (lane c.bytes i e)

/-! ## Prepared points

A prepared point has `4 L` bytes: `P`, then `2^h P`. The functions check that both are points. That
the second is this multiple of the first they take on trust: their specifications hold for strings
that are `trusted`, and nothing is specified for others: there results are wrong and false signatures
can pass. -/

/-- 192 for P-384 and 260 for P-521. -/
def halfBits : Nat := c.bits / 2

/-- The way to make a prepared point: `P` followed by what `mul` writes for the scalar `2^h`. -/
def prepare (P : Bytes) : Bytes := P ++ (mul c (beBytes c.bytes (2 ^ halfBits c)) P).2

/-- What the caller vouches for: if both halves are points, the second is `2^h` times the first. -/
def trusted (PP : Bytes) : Bool :=
  match decodeXY c (PP.take (2 * c.bytes)), decodeXY c (PP.drop (2 * c.bytes)) with
  | some P, some H => c.mul (2 ^ halfBits c) (some P) == some H
  | _, _ => true

/-- `mul2` on the first point, if the second half is a point too; for trusted strings only. -/
def mul2Prepared (a b PP : Bytes) : Status × Bytes :=
  withPoint c (2 * c.bytes) (PP.drop (2 * c.bytes)) fun _ => mul2 c a b (PP.take (2 * c.bytes))

/-- `ecdsaVerify` under the first point, if the second half is a point too; for trusted strings only. -/
def ecdsaVerifyPrepared (rs QQ e : Bytes) : Status :=
  if (decodeXY c (QQ.drop (2 * c.bytes))).isSome then ecdsaVerify c rs (QQ.take (2 * c.bytes)) e
  else .invalid

/-! ## Batches

The state of a batch is an array of words that only these functions read. It stands for a point, its
value, and the specification is in terms of this value. `batchAdd` and `batchFinish` may return 1,
"undecided", in place of what is specified, except that `batchAdd` always refuses what is to be
refused. After a status other than 0 the state has no value. The functions serve the
example scheme. They decide one equation; what this says of the signatures rests on
weights `z_j` that a signer cannot predict (`NistP.Protocol.SchnorrBatch`). -/

/-- The number `q` of different shifts of the weights: 3 for P-384 and 4 for P-521. One call of `batchAdd`
takes up to `8 q` signatures. -/
def groupSize : Nat := c.bits / 128

/-- The value after `batchStart`, which returns 0: `-s G`, with `s` read modulo `n`. -/
def batchStart (s : Bytes) : EPoint := c.neg (c.mul (beNat s % c.n) c.g)

/-- `e_j A_j + (z_j | 1) 2^(130 (j mod q)) R_j` for compressed points `A_j`, `R_j` and 16 bytes `z_j`. -/
def batchTerm (e A z R : Bytes) (j : Nat) : Option EPoint :=
  match decodeC c (lane (c.bytes + 1) j A), decodeC c (lane (c.bytes + 1) j R) with
  | some A, some R =>
    some (c.add (c.mul (beNat (lane c.bytes j e) % c.n) (some A))
      (c.mul ((beNat (lane 16 j z) ||| 1) * 2 ^ (130 * (j % groupSize c))) (some R)))
  | _, _ => none

/-- The value `V` plus the terms below `count`. -/
def batchSum (V : EPoint) (e A z R : Bytes) : (count : Nat) → Option EPoint
  | 0 => some V
  | j + 1 =>
    match batchSum V e A z R j, batchTerm c e A z R j with
    | some W, some T => some (c.add W T)
    | _, _ => none

/-- The value after `batchAdd` with status 0; `none` if the call is refused (status 2). -/
def batchAdd (V : EPoint) (count : Nat) (e A z R : Bytes) : Option EPoint :=
  if 1 ≤ count ∧ count ≤ 8 * groupSize c then batchSum c V e A z R count else none

/-- OK if the value is the point at infinity. -/
def batchFinish (V : EPoint) : Status := if V = none then .ok else .invalid

example : halfBits params384 = 192 ∧ halfBits params521 = 260 ∧ groupSize params384 = 3 ∧
    groupSize params521 = 4 := by decide
example : packStatus [.invalid, .ok, .infinity] = 0b010010 := by decide
example : lane 2 1 [1, 2, 3, 4, 5] = [3, 4] := by decide

end NistP.Api
