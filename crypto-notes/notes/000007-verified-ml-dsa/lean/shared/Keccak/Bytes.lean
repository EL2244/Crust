import Standards.Fips202
import OnLists.Base
/-! The functions of FIPS 202 (note 000014) on byte strings that are lists of numbers, in the order of bits of its section B.1. -/
namespace Keccak
open Standards Fips202 OnLists

def bits (M : List Nat) : Bits := bitsOfBytesLsb (bytes M)
/-- The whole bytes of a bit string. -/
def octets : Bits → List Nat
  | a :: b :: c :: d :: e :: f :: g :: h :: X => natOfBitsLsb [a, b, c, d, e, f, g, h] :: octets X
  | _ => []
/-- Byte p of the output of a function whose argument is the length of the output in bits. -/
@[irreducible] def octet (F : (d : Nat) → Vector Bool d) (p : Nat) : Fin 256 := (bytesOfBitsLsb (n := p + 1) (F _))[p].toFin

/-- The suffix of a function, given as in section B.2 by the byte d that holds it and the first bit of the padding. -/
def suffix (d : Nat) : Bits := (List.range d.log2).map d.testBit
/-- M with the suffix and pad10*1, at a rate of r bytes. -/
def pad (r d : Nat) (M : List Nat) : List Nat :=
  if h : 0 < r then M ++ octets (suffix d ++ @pad10s1 (8 * r) ⟨by omega⟩ (8 * M.length + d.log2)) else M

/-- The state as 200 bytes and as 1600 bits. -/
abbrev St := Fin 200 → Fin 256
def St.bits (s : St) : Vector Bool 1600 := .ofFn fun i => (s ⟨i / 8, by omega⟩).val.testBit (i % 8)
def St.of (S : Vector Bool 1600) : St := fun i => (bytesOfBitsLsb (n := 200) S)[i].toFin
/-- Keccak-f[1600] on bytes. -/
@[irreducible] def onBytes (s : St) : St := .of (KECCAK_f 1600 s.bits)
/-- Byte p of the output of the sponge over π at a rate of r bytes, on M with the suffix in d. -/
@[irreducible] def over (π : St → St) (r d : Nat) (M : List Nat) (p : Nat) : Fin 256 :=
  if h : 0 < r ∧ r < 200 then octet (SPONGE (fun S => (π (.of S)).bits) pad10s1 (8 * r) (bits M ++ suffix d) · (by omega)) p else 0
end Keccak
