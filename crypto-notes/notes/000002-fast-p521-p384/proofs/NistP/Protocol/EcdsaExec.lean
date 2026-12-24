import NistP.Protocol.EncodingExec

/-!
# ECDH and ECDSA, executable

ECDH is the primitive of SP 800-56A rev. 3, section 5.7.1.2, with cofactor one. ECDSA is that of
FIPS 186-5, section 6.4; the digest and the nonce are inputs. This file needs no library beyond Lean's core;
`NistP.Protocol.Ecdh` and `NistP.Protocol.Ecdsa` have the theorems.
-/
namespace NistP.Exec
variable (c : Params)

/-- The shared secret `x(k P)`; `none` if `k P` is the point at infinity. -/
def ecdh (k : Nat) (P : Nat × Nat) : Option Nat := (c.mul k (some P)).map (·.1)

/-- The leftmost `bits` bits of a digest as a number (all of it, if it is shorter). -/
def bits2int (h : Bytes) : Nat := beNat h >>> (8 * h.length - c.bits)

/-- `a G + b P`. -/
def mul2 (a b : Nat) (P : EPoint) : EPoint := c.add (c.mul a c.g) (c.mul b P)

/-- The signature `(r, s)` of the number `e` under the key `d` with the nonce `k`; `none` if
`k G` is the point at infinity or `r` or `s` is zero. The signer then takes another nonce. With
deterministic nonces, RFC 6979 takes the next output of the generator (`NistP.Protocol.Rfc6979`), while
FIPS 186-5 lets the signing fail. -/
def ecdsaSign (d k e : Nat) : Option (Nat × Nat) :=
  match c.mul k c.g with
  | none => none
  | some (x, _) =>
    let r := x % c.n
    let s := invMod k c.n * (e + r * d) % c.n
    if r = 0 ∨ s = 0 then none else some (r, s)

/-- Whether `(r, s)` is a signature of the number `e` under the validated public key `Q`. -/
def ecdsaVerify (Q : Nat × Nat) (e r s : Nat) : Bool :=
  0 < r && r < c.n && 0 < s && s < c.n &&
    let w := invMod s c.n
    match mul2 c (e * w % c.n) (r * w % c.n) (some Q) with
    | none => false
    | some (x, _) => x % c.n == r

/-- The last step of verification on Jacobian coordinates, without an inversion:
`X / Z^2` is `r` or, if that is below `p`, `r + n`. -/
def xMatches (r X Z : Nat) : Bool :=
  Z % c.p != 0 &&
    (r * (Z * Z) % c.p == X % c.p || (r + c.n < c.p && (r + c.n) * (Z * Z) % c.p == X % c.p))

end NistP.Exec
