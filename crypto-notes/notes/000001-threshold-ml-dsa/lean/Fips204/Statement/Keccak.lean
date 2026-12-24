import Common.Basic
import Common.Seal
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Logic.Function.Iterate
import Standards.Rfc9861
import Standards.Sp800185
/-!
# Keccak, SHA-3, SHAKE, TurboSHAKE and cSHAKE

The functions are those of note 000014 (FIPS 202, RFC 9861 and NIST SP 800-185), in the types of this note. Inputs are
whole bytes, whose bits are read low end first (FIPS 202, B.1). The output of a sponge is a stream, which a caller reads to
any length: byte i is the last byte of the output of i + 1 bytes. Where a document restricts an input, the second branch
gives a value outside the range, on which the document says nothing.

The seal (Common.Seal) is the identity. A state, as code holds it, has 25 lanes of 64 bits. Bit i of the state string is bit i mod 64 of lane i / 64.
-/
namespace Fips204

export Common (q Fq Bytes modpm)

/-- The n items of x from place i on. -/
def part {α : Type} (x : List α) (i n : ℕ) : List α := (x.drop i).take n

namespace Adapt

open Standards (Bits bitsOfBytesLsb bytesOfBitsLsb natOfBitsLsb first)
/-- Bytes of this note as bytes of note 000014, and back. -/
abbrev bytesOut (x : Bytes) : Standards.Bytes := x.map (BitVec.ofFin (w := 8))
def bytesIn (x : Standards.Bytes) : Bytes := x.map BitVec.toFin
/-- The bits of a string of bytes, and the whole bytes of a string of bits. -/
abbrev bits (x : Bytes) : Bits := bitsOfBytesLsb (bytesOut x)
def ofBits (y : Bits) : Bytes := bytesIn (bytesOfBitsLsb (n := y.length / 8) (first _ y (Nat.mul_div_le ..))).toList
/-- The last of i + 1 bytes. -/
def last (i : ℕ) (y : Vector Bool (8 * (i + 1))) : Fin 256 := Seal.wrap (bytesOfBitsLsb y)[i].toFin
/-- The string of 25 lanes, and the lanes of a string. -/
def ofLanes (A : Vector (BitVec 64) 25) : Vector Bool 1600 := .ofFn fun i => A[i.val / 64].getLsbD (i % 64)
def toLanes (S : Vector Bool 1600) : Vector (BitVec 64) 25 :=
  Seal.wrap <| .ofFn fun l => .ofNat 64 (natOfBitsLsb (part S.toList (64 * l) 64))
/-- The suffix that a domain byte d holds: its bits below the highest one. -/
def suffix (d : Fin 256) : Bits := (List.range d.val.log2).map d.val.testBit
end Adapt

namespace Keccak
open Adapt
open Standards.Fips202 Standards.Rfc9861 Standards.Sp800185
set_option exponentiation.threshold 2040

/-! ## States on lanes -/

abbrev Lane := BitVec 64
abbrev State := Vector Lane 25
def lane (A : State) (l : ℕ) : Lane := A[l]?.getD 0
/-- Keccak-f[1600]. -/
@[irreducible] def keccakF (A : State) : State := toLanes (KECCAK_f 1600 (ofLanes A))
/-- Keccak-p[1600, n]. TurboSHAKE uses n = 12. -/
@[irreducible] def keccakP (n : ℕ) (A : State) : State := toLanes (KECCAK_p 1600 n (ofLanes A))
def readByte (A : State) (i : ℕ) : Fin 256 := .ofNat 256 (lane A (i / 8) >>> (8 * (i % 8))).toNat
def xorByte (A : State) (i : ℕ) (b : Fin 256) : State :=
  A.setIfInBounds (i / 8) (lane A (i / 8) ^^^ BitVec.ofNat 64 b <<< (8 * (i % 8)))
def xorBlock (A : State) (P : Bytes) : State := P.zipIdx.foldl (fun A x => xorByte A x.2 x.1) A
/-- The state of a sponge on Keccak-p[1600, n] with a rate of r bytes after the whole blocks of P. -/
def absorbP (r n : ℕ) (P : Bytes) : State :=
  (List.range (P.length / r)).foldl (fun A i => keccakP n (xorBlock A (part P (r * i) r))) (Vector.replicate 25 0)
/-- The same on Keccak-f. -/
def absorb (r : ℕ) (P : Bytes) : State :=
  (List.range (P.length / r)).foldl (fun A i => keccakF (xorBlock A (part P (r * i) r))) (Vector.replicate 25 0)
/-- The input M with its padding, as code forms it. The byte d holds the suffix of the domain and the first bit of pad10*1. -/
def pad (r : ℕ) (d : Fin 256) (M : Bytes) : Bytes :=
  let n := r - M.length % r
  M ++ if n = 1 then [d + 0x80] else d :: List.replicate (n - 2) 0 ++ [0x80]

/-! ## The sponge at a rate of r bytes -/

/-- SPONGE[Keccak-p[1600, n], pad10*1, 8 r] on M and the suffix of d. -/
@[irreducible] def spongeP (r n : ℕ) (d : Fin 256) (M : Bytes) (i : ℕ) : Fin 256 :=
  if h : (0 < 8 * r ∧ 8 * r < 1600) ∧ 0 < d ∧ d < 128 then
    last i (SPONGE (KECCAK_p 1600 n) pad10s1 (8 * r) (bits M ++ suffix d) _ h.1)
  else readByte ((keccakP n)^[i / r] (absorbP r n (pad r d M))) (i % r)
/-- The same on Keccak-f. -/
@[irreducible] def sponge (r : ℕ) (d : Fin 256) (M : Bytes) (i : ℕ) : Fin 256 := spongeP r 24 d M i

/-! ## FIPS 202, section 6 -/

@[irreducible] def shake128 : Bytes → ℕ → Fin 256 := fun M i => last i (SHAKE128 (bits M) _)
@[irreducible] def shake256 : Bytes → ℕ → Fin 256 := fun M i => last i (SHAKE256 (bits M) _)
/-- SHA3 with a digest of n bytes (28, 32, 48 or 64). -/
@[irreducible] def sha3 (n : ℕ) (M : Bytes) : Bytes := Seal.wrap <|
  if n = 28 then ofBits (SHA3_224 (bits M)).toList else if n = 32 then ofBits (SHA3_256 (bits M)).toList
  else if n = 48 then ofBits (SHA3_384 (bits M)).toList else if n = 64 then ofBits (SHA3_512 (bits M)).toList
  else List.ofFn fun i : Fin n => sponge (200 - 2 * n) 0x06 M i

/-! ## RFC 9861 -/

/-- TurboSHAKE128 and TurboSHAKE256, with the domain byte d in 0x01 to 0x7F. -/
@[irreducible] def turboShake128 (d : Fin 256) : Bytes → ℕ → Fin 256 := fun M i => Seal.wrap <|
  if h : IsSeparator (.ofFin d) then (TurboSHAKE128 (bytesOut M) (.ofFin d) (i + 1) h)[i].toFin else spongeP 168 12 d M i
@[irreducible] def turboShake256 (d : Fin 256) : Bytes → ℕ → Fin 256 := fun M i => Seal.wrap <|
  if h : IsSeparator (.ofFin d) then (TurboSHAKE256 (bytesOut M) (.ofFin d) (i + 1) h)[i].toFin else spongeP 136 12 d M i

/-! ## SP 800-185, sections 2.3, 3.3 and 4.3.1 -/

@[irreducible] def leftEncode (x : ℕ) : Bytes :=
  if h : x < 2 ^ 2040 then ofBits (left_encode x h)
  else ((Nat.digits 256 x).length :: (Nat.digits 256 x).reverse).map (.ofNat 256)
@[irreducible] def rightEncode (x : ℕ) : Bytes :=
  if h : x < 2 ^ 2040 then ofBits (right_encode x h)
  else ((Nat.digits 256 x).reverse ++ [(Nat.digits 256 x).length]).map (.ofNat 256)
@[irreducible] def encodeString (S : Bytes) : Bytes :=
  if h : (bits S).length < 2 ^ 2040 then ofBits (encode_string (bits S) h) else leftEncode (8 * S.length) ++ S
@[irreducible] def bytepad (X : Bytes) (w : ℕ) : Bytes :=
  if h : w ≠ 0 ∧ w < 2 ^ 2040 then ofBits (@Standards.Sp800185.bytepad (bits X) w ⟨h.1⟩ h.2)
  else let z := leftEncode w ++ X; z ++ List.replicate ((w - z.length % w) % w) 0
/-- cSHAKE256(X, L, N, S). -/
@[irreducible] def cshake256N (N S X : Bytes) : ℕ → Fin 256 :=
  if h : (bits N).length < 2 ^ 2040 ∧ (bits S).length < 2 ^ 2040 then
    fun i => last i (cSHAKE256 (bits X) _ (bits N) (bits S) h)
  else sponge 136 0x04 (bytepad (encodeString N ++ encodeString S) 136 ++ X)
/-- cSHAKE256(X, L, "", S). -/
def cshake256 (S X : Bytes) : ℕ → Fin 256 := cshake256N [] S X
/-- KMACXOF256(K, X, L, S). -/
@[irreducible] def kmacXof256 (K X S : Bytes) : ℕ → Fin 256 :=
  if h : (bits K).length < 2 ^ 2040 ∧ (bits S).length < 2 ^ 2040 then
    fun i => last i (KMACXOF256 (bits K) (bits X) _ (bits S) h)
  else cshake256N [0x4B, 0x4D, 0x41, 0x43] S (bytepad (encodeString K) 136 ++ X ++ rightEncode 0)

end Keccak
end Fips204
