import NistP.Protocol.EcdsaExec

/-!
# Functions on keys, points and signatures, from bytes to bytes

One definition for each function: what it returns and what it writes. These are the specifications
that code is held against. They run, slowly. Further functions are in `NistP.Protocol.ApiMoreExec`
and `NistP.Protocol.SchnorrCheckExec`.

`L` is `c.bytes`. The intended lengths are `L` bytes for a number, `2 L` for a point `x || y`, for a
signature `r || s` and for the input of `scalarReduceWide`, `L + 1` for a compressed point. Here points
and signatures of another length are refused, and numbers of any length are read. The point at
infinity has no encoding: the zeros that stand for "no result" are refused as an input. Values only
are modelled; that outputs may overlap inputs, and anything about time, is not. `NistP.Protocol.Standards` ties
those of ECDH, ECDSA and the encodings to SEC 1 and SP 800-56A.
This file needs no library beyond Lean's core; `NistP.Protocol.Api` says what each means in the group.
-/
namespace NistP.Api
open NistP.Exec

/-- A result, the point at infinity, or an input that is refused. -/
inductive Status where
  | ok | infinity | invalid
  deriving Repr, DecidableEq

def Status.code : Status → Nat
  | .ok => 0
  | .infinity => 1
  | .invalid => 2

variable (c : Params)

/-- A point as a result: `x || y`, or zeros and the status for infinity. -/
def outPoint : EPoint → Status × Bytes
  | none => (.infinity, zeros (2 * c.bytes))
  | some P => (.ok, encodeXY c (some P))

/-- Goes on with a validated point, or refuses and writes `len` zeros. -/
def withPoint (len : Nat) (P : Bytes) (f : Nat × Nat → Status × Bytes) : Status × Bytes :=
  match decodeXY c P with
  | none => (.invalid, zeros len)
  | some Q => f Q

/-- `k G`, with `k` read modulo `n`. -/
def mulBase (k : Bytes) : Status × Bytes := outPoint c (c.mul (beNat k % c.n) c.g)

/-- `k P`, with `k` read modulo `n`. An invalid point takes precedence over `k = 0`. -/
def mul (k P : Bytes) : Status × Bytes :=
  withPoint c (2 * c.bytes) P fun Q => outPoint c (c.mul (beNat k % c.n) (some Q))

/-- The x-coordinate of `k P`, `L` bytes. The key is read modulo `n`, and not tested for its range. -/
def ecdh (k P : Bytes) : Status × Bytes :=
  withPoint c c.bytes P fun Q =>
    match Exec.ecdh c (beNat k % c.n) Q with
    | none => (.infinity, zeros c.bytes)
    | some x => (.ok, beBytes c.bytes x)

/-- `a G + b P`, with `a` and `b` read modulo `n`. -/
def mul2 (a b P : Bytes) : Status × Bytes :=
  withPoint c (2 * c.bytes) P fun Q =>
    outPoint c (Exec.mul2 c (beNat a % c.n) (beNat b % c.n) (some Q))

/-- The sum of two finite points. -/
def add (P Q : Bytes) : Status × Bytes :=
  withPoint c (2 * c.bytes) P fun P =>
    withPoint c (2 * c.bytes) Q fun Q => outPoint c (c.add (some P) (some Q))

def pointCheck (P : Bytes) : Status := if (decodeXY c P).isSome then .ok else .invalid

/-- `x || y` from the compressed form. -/
def decompress (P : Bytes) : Status × Bytes :=
  match decodeC c P with
  | none => (.invalid, zeros (2 * c.bytes))
  | some Q => (.ok, encodeXY c (some Q))

/-- `r || s`. Key and nonce must be in `[1, n-1]`; `e` counts modulo `n`. -/
def ecdsaSign (d k e : Bytes) : Status × Bytes :=
  if 0 < beNat d ∧ beNat d < c.n ∧ 0 < beNat k ∧ beNat k < c.n then
    match Exec.ecdsaSign c (beNat d) (beNat k) (beNat e) with
    | none => (.infinity, zeros (2 * c.bytes))
    | some (r, s) => (.ok, beBytes c.bytes r ++ beBytes c.bytes s)
  else (.invalid, zeros (2 * c.bytes))

/-- OK or invalid; `e` counts modulo `n`. -/
def ecdsaVerify (rs Q e : Bytes) : Status :=
  match decodeXY c Q with
  | none => .invalid
  | some Q =>
    if rs.length = 2 * c.bytes ∧
        Exec.ecdsaVerify c Q (beNat e) (beNat (rs.take c.bytes)) (beNat (rs.drop c.bytes)) then .ok
    else .invalid

/-- `digest_to_e`: `bits2int` of a digest of any length, as `L` bytes. -/
def digestToE (h : Bytes) : Bytes := beBytes c.bytes (bits2int c h)

def scalarAdd (a b : Bytes) : Bytes := beBytes c.bytes ((beNat a + beNat b) % c.n)

def scalarMul (a b : Bytes) : Bytes := beBytes c.bytes (beNat a * beNat b % c.n)

/-- The inverse modulo `n`, and zero for zero. -/
def scalarInv (a : Bytes) : Bytes := beBytes c.bytes (invMod (beNat a) c.n)

def scalarReduceWide (w : Bytes) : Bytes := beBytes c.bytes (beNat w % c.n)

end NistP.Api
