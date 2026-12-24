import NistP.Protocol.ApiExec
import NistP.Spec.Curve
import Standards.Fips180
import Standards.Rfc6979
import Standards.Sec1

/-!
# The terms in which the executable specification is compared with the standards

The standards are the definitions of note 000014, under `Standards`. Here `Bytes`, `Curve` and `zeros` are those of `NistP`.
-/
namespace NistP.Tie
open Api Standards Standards.Sec1

/-- Our bytes are `UInt8`, those of the standards `BitVec 8`. -/
def toLib (m : Bytes) : Standards.Bytes := m.map (·.toBitVec)
def ofLib (M : Standards.Bytes) : Bytes := M.map .ofBitVec

/-- SEC 1, 2.3.8. -/
def int (m : Bytes) : ℕ := octetsToInteger (toLib m)

/-- SEC 1, 2.3.7, and nothing if `x` does not fit. -/
def octets (len x : ℕ) : Bytes := if h : x < 2 ^ (8 * len) then ofLib (integerToOctets x len h) else []

/-- The domain parameters `T` of SP 800-186 and the numbers `c` of the executable specification that are
to stand for them. -/
inductive Nist : {K : Fq} → Domain K → Params → Prop
  | p384 : Nist Sp800186.P384 params384
  | p521 : Nist Sp800186.P521 params521

/-- The length `hlen` in bytes that names a hash function of FIPS 180-4. -/
inductive Sha : ℕ → Hash → Prop
  | sha384 : Sha 48 Fips180.SHA384.bytes
  | sha512 : Sha 64 Fips180.SHA512.bytes

variable {K : Fq} (T : Domain K)

/-- A point as the functions of `ApiExec` return it: the uncompressed form without its first octet, or zeros and the
status for infinity. -/
def returns : Point K → Status × Bytes
  | none => (.infinity, zeros (2 * mlen K))
  | some P => (.ok, (ofLib (pointToOctets false (some P))).drop 1)

/-- With `04` in front, the string is read by SEC 1, 2.3.4. -/
def point (m : Bytes) : Option (Point K) := octetsToPoint T.toCurve (0x04 :: toLib m)

/-- A point as the functions of `ApiExec` take it. If it is invalid, they say so and write `len` zeros. -/
def takes (len : ℕ) (m : Bytes) (f : Point K → Status × Bytes) : Status × Bytes :=
  match point T m with
  | none => (.invalid, zeros len)
  | some P => f P

/-- Our functions take a digest `h`, SEC 1 a hash function `H` and a message `M`. Here `H` takes `M`, and its value gives the
same integer `e` in 4.1.3, step 5, as `h`. This holds in particular if `h` is the value. -/
def Digest (H : Hash) (M : Standards.Bytes) (h : Bytes) : Prop :=
  ∃ v, hash H M = some v ∧ deriveInteger T v = deriveInteger T (whole (toLib h))

/-- SEC 1, 4.1.3, where every selection in step 1 gives `k` and step 3 has no further criteria on `r`. The result is `none` if the loop does not end,
since each turn returns to step 1, or if `H` refuses `M`. -/
def signature (H : Hash) (M : Standards.Bytes) (d k : Interval T.n) : Option (ℕ × ℕ) :=
  (sign T H d M (fun _ => k) fun _ => true).join

open Rfc6979 in
/-- RFC 6979, 3.2 with the additional data `x` of 3.6: the number of step h.3 in the first turn, for the key `d` and the digest `h`. -/
def first (H : Hash) (d : ℕ) (h x : Bytes) (hd : d < T.n) (hx : H.B + H.L + 1 + 2 * rolen T.n + (toLib x).length < H.max) : ℕ :=
  let (K, V) := seed H ((int2octets T.n d ++ bits2octets T.n (bitsOfBytesMsb (toLib h))).toList ++ toLib x)
  bits2int T.n (fill H (qlen T.n) K V []).2

/-! ## The group of `Spec/Curve` -/
variable (C : Curve)

instance : NeZero C.p := ⟨C.p_prime.ne_zero⟩
instance : NeZero C.n := ⟨C.n_prime.ne_zero⟩

/-- The curve, the base point and the domain parameters that the numbers of `C` name. -/
def curve : Standards.Curve (.prime C.p) := { a := -3, b := .ofNat _ C.b }
def base : GF C.p × GF C.p := (.ofNat _ C.gx, .ofNat _ C.gy)
@[reducible] def domain : Domain (.prime C.p) := { toCurve := curve C, G := base C, n := C.n, h := 1 }

variable {C}

/-- An element of `ZMod p` as an element of `GF p`. -/
def element (x : C.F) : GF C.p := .ofNat _ x.val

/-- A point of the group as a point of the standards. -/
def toPoint : C.Point → Point (.prime C.p)
  | .zero => none
  | .some x y _ => some (element x, element y)

end NistP.Tie
