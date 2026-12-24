import NistP.Protocol.ApiExec

/-!
# The equation of a Schnorr signature, from bytes to a status

The specifications `schnorrCheck` and `schnorrCheckXY`, on which the example scheme builds its
verification. This file needs no library beyond Lean's core.
-/
namespace NistP.Api
open NistP.Exec
variable (c : Params)

/-- OK if `s < n`, the key has been decoded, `R` is a compressed point and `s G = R + e A`, with `e` read
modulo `n`; else invalid. -/
def schnorrCheckWith (key : Option (Nat × Nat)) (s e R : Bytes) : Status :=
  match key, decodeC c R with
  | some A, some R =>
    if beNat s < c.n ∧ c.mul (beNat s) c.g = c.add (some R) (c.mul (beNat e % c.n) (some A)) then .ok
    else .invalid
  | _, _ => .invalid

/-- The key is compressed. -/
def schnorrCheck (s e A R : Bytes) : Status := schnorrCheckWith c (decodeC c A) s e R

/-- The key is `x || y`. -/
def schnorrCheckXY (s e A R : Bytes) : Status := schnorrCheckWith c (decodeXY c A) s e R

end NistP.Api
