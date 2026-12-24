import Channels.Statement.Composite
import Standards.Fips186
/-! # The handshake of peer links: the map from a draw to a scalar

The function `scalar` of commonware/handshake/src/ext.rs, read by hand: each line of the source stands above its reading. A
`u8` is a vector of 8 bits and an `i16` one of 16, on which addition and subtraction wrap and the shift keeps the sign.
`black_box` is the identity. The order n of P-521 and the conversions are those of note 000014. -/
namespace Channels.Curve
open Standards Fips186

/-- `ORDER_LESS_ONE`. -/
def orderLessOne : Vector Byte 66 := #v[
    0x01, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfa,
    0x51, 0x86, 0x87, 0x83, 0xbf, 0x2f, 0x96, 0x6b, 0x7f, 0xcc, 0x01, 0x48, 0xf7, 0x09, 0xa5, 0xd0, 0x3b,
    0xb5, 0xc9, 0xb8, 0x89, 0x9c, 0x47, 0xae, 0xbb, 0x6f, 0xb7, 0x1e, 0x91, 0x38, 0x64, 0x08]
/-- `into` from `u8` to `i16`: zeros fill the high byte. -/
def into (x : Byte) : BitVec 16 := x.setWidth 16
/-- `as u8`: the low byte. -/
def asU8 (x : BitVec 16) : Byte := x.setWidth 8

/-- What the function leaves in `out`, whose bytes it overwrites first. -/
def scalar (draw : Vector Byte 98) : Vector Byte 66 := Id.run do
  -- > fn scalar(draw: &[u8; 98], out: &mut Secret<66>) {
  -- > out.0.copy_from_slice(&draw[..66]);
  let mut out : Vector Byte 66 := first 66 draw
  -- > out.0[0] &= 1;
  out := out.set 0 (out[0] &&& 1)
  -- > let mut borrow = 0i16;
  let mut borrow : BitVec 16 := 0
  -- > for i in (0..66).rev() {
  for i in (List.finRange 66).reverse do
    -- > borrow = borrow.wrapping_add(out.0[i].into()).wrapping_sub(ORDER_LESS_ONE[i].into()) >> 8;
    borrow := (borrow + into out[i] - into orderLessOne[i]).sshiftRight 8
  -- > }
  -- > let (mask, mut carry) = (!black_box(borrow as u8), 1i16);
  let mask := ~~~(asU8 borrow)
  let mut carry : BitVec 16 := 1
  -- > for i in (0..66).rev() {
  for i in (List.finRange 66).reverse do
    -- > carry = carry.wrapping_add(out.0[i].into()).wrapping_sub((ORDER_LESS_ONE[i] & mask).into());
    carry := carry + into out[i] - into (orderLessOne[i] &&& mask)
    -- > out.0[i] = carry as u8;
    out := out.set i (asU8 carry)
    -- > carry >>= 8;
    carry := carry.sshiftRight 8
  -- > }
  -- > }
  return out

/-- The order of the base point. -/
abbrev n : ℕ := Sp800186.P521.n
/-- The last 521 bits of the first 66 bytes. -/
def bits (draw : Vector Byte 98) : Vector Bool 521 := first 521 ((bitsOfBytesMsb draw).drop 7) (by simp)

/-- **The map reduces.** The 66 bytes, high end first, are (v mod (n − 1)) + 1, which lies from 1 to n − 1. -/
def Reduces : Prop := ∀ draw : Vector Byte 98,
  natOfBytesBE (scalar draw) = natOfBytesBE (draw.toList.take 66) % 2 ^ 521 % (n - 1) + 1 ∧
  1 ≤ natOfBytesBE (scalar draw) ∧ natOfBytesBE (scalar draw) ≤ n - 1
/-- **The map is the standard's.** On the 521 bits, A.2.1 of FIPS 186-5 gives a key pair at each bound 2^-t on the bias from
t = 64 to 261, and the bytes are its private key as B.2.3 writes it. -/
def Converts : Prop := ∀ (draw : Vector Byte 98) (t : ℕ) (h : t ≥ 64), t ≤ 261 →
  ∃ d Q fits, keyPairExtraBits Sp800186.P521 t (some (bits draw)) h = some (d, Q) ∧
    scalar draw = integerToOctetString d.1 66 fits

open Common Consensus
/-- The scalar of a draw of the games, as a number. -/
def value (x : Scalar) : ℕ := natOfBytesBE (scalar (first 98 (x.1.map BitVec.ofFin) (by simp)))
instance : Nonempty (Fin (n - 1)) := ⟨⟨0, by decide +kernel⟩⟩
/-- ρ / 2^521, for the number ρ of scalars with two preimages. -/
noncomputable def excess : ℝ := (2 ^ 521 - (n - 1)) / 2 ^ 521

/-- **Near to uniform.** No event tells a drawn scalar from one that is uniform from 1 to n − 1 by more than ρ / 2^521, which
is below 2^(-262.4). -/
def NearUniform : Prop := excess < 2 ^ (-262.4 : ℝ) ∧ ∀ E : ℕ → Prop,
  |chance ((fun x => E (value x)) <$> sample (unif Scalar)) -
    chance ((fun k => E (k.1 + 1)) <$> sample (unif (Fin (n - 1))))| ≤ excess
/-- **Fresh points.** If distinct scalars give distinct points, no point has a probability above 2^-520. -/
def FreshPoints : Prop := ∀ (X : Parts) (point : ℕ → Channels.Point), Set.InjOn point (Set.Icc 1 (n - 1)) →
  (∀ x : Scalar, X.base x.1 = point (value x)) →
  ∀ P, chance ((fun x : Scalar => X.base x.1 = P) <$> sample (unif Scalar)) ≤ 1 / 2 ^ 520

end Channels.Curve
