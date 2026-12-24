import NistP.Protocol.Bytes
import Mathlib.Data.Nat.Size
/-! # Signatures in DER (ITU-T X.690; the type ECDSA-Sig-Value of SEC 1, C.5, and RFC 3279, 2.2.3) -/
namespace NistP.Der

/-- 8.1.3 and 10.1: the definite form, in the fewest octets. -/
def length (n : ℕ) : Bytes :=
  if n < 128 then [.ofNat n] else let k := (n.size + 7) / 8; .ofNat (128 + k) :: beBytes k n

/-- 8.1.1: identifier, length, contents. -/
def element (tag : UInt8) (contents : Bytes) : Bytes := tag :: length contents.length ++ contents

/-- 8.3, for a number that is not negative: two's complement in the fewest octets that hold its bits and the sign. -/
def integer (n : ℕ) : Bytes := element 2 (beBytes (n.size / 8 + 1) n)

/-- 8.9: SEQUENCE { r INTEGER, s INTEGER }. -/
def signature (r s : ℕ) : Bytes := element 0x30 (integer r ++ integer s)

open Classical in
/-- r ‖ s in `size` octets each, of a signature whose numbers fit, or else nothing. -/
noncomputable def raw (size : ℕ) (der : Bytes) : Bytes :=
  if h : ∃ x : ℕ × ℕ, (x.1 < 256 ^ size ∧ x.2 < 256 ^ size) ∧ der = signature x.1 x.2 then beBytes size h.choose.1 ++ beBytes size h.choose.2 else []

#guard signature 0 127 = [0x30, 6, 2, 1, 0, 2, 1, 0x7f]
#guard signature 128 256 = [0x30, 8, 2, 2, 0, 0x80, 2, 2, 1, 0]
#guard (signature (2 ^ 521 - 1) (2 ^ 520)).take 6 = [0x30, 0x81, 0x88, 2, 0x42, 1]

end NistP.Der
