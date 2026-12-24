import NistP.Spec.Exec
import NistP.Protocol.Bytes

/-!
# Encodings of points, executable

SEC 1 (version 2.0), sections 2.3.3 and 2.3.4; SP 800-56A rev. 3, section 5.6.2.3.3 for the
validation (the cofactor is one, so a point of the curve needs no further test).
Decoders return `none` where they refuse. This file needs no library beyond Lean's core;
`NistP.Protocol.Encoding` has the theorems.
-/
namespace NistP.Exec
variable (c : Params)

/-- `x^3 - 3x + b` modulo `p`. -/
def rhs (x : Nat) : Nat := (x * x * x + (c.p - 3) * x + c.b) % c.p

/-- `v^((p+1)/4)`, a square root of `v` if there is one, since `p = 3 mod 4`. -/
def sqrtCand (v : Nat) : Nat := powMod v ((c.p + 1) / 4) c.p

/-- The point with the given `x` whose `y` is odd or even as asked. -/
def liftX (x : Nat) (odd : Bool) : Option (Nat × Nat) :=
  let v := rhs c x
  let y := sqrtCand c v
  if x < c.p ∧ y * y % c.p = v then
    some (x, if (y % 2 == 1) = odd then y else (c.p - y) % c.p)
  else none

/-- `x || y`; the point at infinity has no such form and gives zeros, which are no point. -/
def encodeXY : EPoint → Bytes
  | none => zeros (2 * c.bytes)
  | some (x, y) => beBytes c.bytes x ++ beBytes c.bytes y

/-- A finite point from `x || y`, with full validation. -/
def decodeXY (bs : Bytes) : Option (Nat × Nat) :=
  let x := beNat (bs.take c.bytes)
  let y := beNat (bs.drop c.bytes)
  if bs.length = 2 * c.bytes ∧ c.onCurve x y then some (x, y) else none

/-- SEC 1 uncompressed form: `04 || x || y`, and `00` for the point at infinity. -/
def encodeU : EPoint → Bytes
  | none => [0]
  | some P => 4 :: encodeXY c (some P)

/-- SEC 1 compressed form: `02 || x` for even `y`, `03 || x` for odd `y`, and `00` for the point at
infinity. -/
def encodeC : EPoint → Bytes
  | none => [0]
  | some (x, y) => (if y % 2 == 1 then 3 else 2) :: beBytes c.bytes x

/-- A finite point from the compressed form. -/
def decodeC : Bytes → Option (Nat × Nat)
  | [] => none
  | t :: bs => if bs.length = c.bytes ∧ (t = 2 ∨ t = 3) then liftX c (beNat bs) (t == 3) else none

/-- Any point from any of the three SEC 1 forms. -/
def decodeSec1 : Bytes → Option EPoint
  | [] => none
  | t :: bs =>
    if t = 0 then (if bs = [] then some none else none)
    else if t = 4 then (decodeXY c bs).map some
    else (decodeC c (t :: bs)).map some

example : decodeC params384 (encodeC params384 params384.g) = params384.g := by decide +kernel
example : decodeC params521 (encodeC params521 params521.g) = params521.g := by decide +kernel
example : decodeXY params521 (encodeXY params521 params521.g) = params521.g := by decide +kernel
example : decodeXY params384 (encodeXY params384 none) = none := by decide +kernel
example : liftX params384 1 true = none := by decide +kernel

end NistP.Exec
