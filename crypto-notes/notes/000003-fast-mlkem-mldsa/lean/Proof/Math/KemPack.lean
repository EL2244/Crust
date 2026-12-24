import Proof.Math.KemLayers
import Proof.Math.DsaPack
/-! # The encodings of FIPS 203 as digits of numbers -/
namespace PQ.Math.Kem
open Spec Spec.Kem PQ.Math.Dsa
open Spec.Keccak (little)

theorem ofBits_eq (b : Nat → Nat) (n : Nat) : ofBits b n = join 1 ((List.range n).map b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ofBits, List.range_succ, List.map_append, List.sum_append, join_append] at *
    simp [ih, join, Nat.mul_comm]

theorem ofBits_digits (c x i : Nat) : ofBits (fun j => digit 1 x (i * c + j)) c = digit c x i := by
  have : (List.range c).map (fun j => digit 1 x (i * c + j)) = digits 1 (x / 2 ^ (c * i)) c :=
    List.map_congr_left fun j _ => by simp [digit, Nat.div_div_eq_div_mul, Nat.pow_add, Nat.mul_comm]
  rw [ofBits_eq, this, join_digits, Nat.one_mul, digit]

theorem bits_eq (a d : Nat) : (List.range d).map (fun j => a / 2 ^ j % 2) = Spec.Dsa.integerToBits a d := by
  rw [integerToBits_eq, digits]; exact List.map_congr_left fun j _ => by simp [digit]

theorem bit_at (B : Bytes) (j : Nat) : (Kem.bytesToBits B).toArray[j]! = digit 1 (little B) j := by
  have : Kem.bytesToBits B = Spec.Dsa.bytesToBits B := by simp only [Kem.bytesToBits, bits_eq]; rfl
  have e := bytesToBits_getD B j
  rw [this, digit, Nat.one_mul, Nat.pow_one, ← e]
  simp [List.getElem!_eq_getElem?_getD]

theorem byteDecode_eq (d : Nat) (B : Bytes) : byteDecode d B = digits d (little B) 256 := by
  simp only [byteDecode, bit_at, ofBits_digits]; rfl

@[simp] theorem length_byteDecode (d : Nat) (B : Bytes) : (byteDecode d B).length = 256 := by simp [byteDecode]

theorem bitsToBytes_eq {b : List Nat} (h : ∀ x ∈ b, x < 2 ^ 1) : bitsToBytes b = Spec.Dsa.integerToBytes (join 1 b) (b.length / 8) := by
  rw [integerToBytes_eq, digits, List.map_map, bitsToBytes]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp, ← ofBits_digits]
  congr 2; funext j
  rw [digit_join h, Nat.mul_comm]; simp [List.getElem!_eq_getElem?_getD]

theorem byteEncode_eq (d : Nat) {F : List Nat} (hl : F.length = 256) (h : ∀ x ∈ F, x < 2 ^ d) :
    byteEncode d F = Spec.Dsa.integerToBytes (join d F) (32 * d) := by
  simp only [byteEncode, bits_eq]
  rw [bitsToBytes_eq (bits_flatMap d (fun x => x) F), join_flatMap d (fun x => x), length_bits d (fun x => x), hl,
    List.map_congr_left (f := fun x => x % 2 ^ d) (g := id) fun x hx => Nat.mod_eq_of_lt (h x hx), List.map_id, show d * 256 / 8 = 32 * d by omega]

theorem length_byteEncode (d : Nat) {F : List Nat} (hl : F.length = 256) : (byteEncode d F).length = 32 * d := by
  simp only [byteEncode, bits_eq, bitsToBytes, List.length_map, List.length_range]
  rw [length_bits d (fun x => x), hl]; omega

/-- The number of ones among `η` bits from bit `o` on. -/
def ones (x o η : Nat) : Nat := ((List.range η).map fun j => digit 1 x (o + j)).sum

theorem cbd_eq (η : Nat) (B : Bytes) : samplePolyCBD η B =
    poly fun i => Fin.ofNat q (ones (little B) (2 * i * η) η) - Fin.ofNat q (ones (little B) (2 * i * η + η) η) := by
  simp only [samplePolyCBD, bit_at]; rfl

end PQ.Math.Kem
