import Proof.Common.Lanes16
import Proof.Model.Memory

/-!
# Reads inside a region of bytes

The bytes at an offset of a region are digits of the number of the region, and a load of two
bytes inside a region of 32 bytes is a lane of the load of the region.

The file imports the memory and the lanes alone, so a proof of either architecture imports it
without the model of the other.
-/

namespace FrodoAsm

/-- Digit `i` of the number `n` in base `2 ^ w`. -/
def radix_digit (w n i : Nat) : Nat := n / 2 ^ (w * i) % 2 ^ w

/-! ## Bytes inside a region -/

/-- A read of `k` bytes at offset `k * i` of a region of `n` bytes is digit `i` of the number
of the region in base `2 ^ (8 * k)`. -/
theorem load_nat_eq_radix_digit_of_inside (a : BitVec 64) (k i n : Nat) (m : Memory)
    (h : k * i + k ≤ n) :
    load_nat (a + BitVec.ofNat 64 (k * i)) k m = radix_digit (8 * k) (load_nat a n m) i := by
  rw [load_nat_of_inside a (k * i) k n m h, radix_digit, Nat.mul_assoc]

/-! ## The number of a load of a word -/

/-- The number of a load of a word of `n` bits is the number of its `n / 8` bytes. -/
theorem toNat_load_bits {n : Nat} (a : BitVec 64) (m : Memory) :
    (load_bits a m : BitVec n).toNat = load_nat a (n / 8) m := by
  have hle : 8 * (n / 8) ≤ n := Nat.mul_div_le n 8
  have hlt : load_nat a (n / 8) m < 2 ^ n :=
    Nat.lt_of_lt_of_le (load_nat_lt a (n / 8) m) (Nat.pow_le_pow_right Nat.two_pos hle)
  show (BitVec.ofNat n (load_nat a (n / 8) m)).toNat = load_nat a (n / 8) m
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- The number of a load of 32 bytes as a word is the number of the 32 bytes. -/
theorem toNat_load256 (b : BitVec 64) (m : Memory) :
    (load256 b m).toNat = load_nat b 32 m :=
  toNat_load_bits (n := 256) b m

/-! ## A lane of a load -/

/-- The number of field `j` of a word, of its fields of `w` bits, is digit `j` of the number of
the word in base `2 ^ w`. Past the end of the word both sides are zero. -/
theorem toNat_bits_at_eq_radix_digit {N : Nat} (x : BitVec N) (w j : Nat) :
    (bits_at x (w * j) w : BitVec w).toNat = radix_digit w x.toNat j := by
  -- The number of the field is the quotient of the number of the word by `2 ^ (w * j)`, modulo
  -- `2 ^ w` once for the field and once for the resizing to its own width.
  rw [bits_at, radix_digit, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_mod]

/-- A load of two bytes at lane `j` of a region of 32 bytes is lane `j` of the load of the
region. -/
theorem load16_of_load256 (b : BitVec 64) (m : Memory) (j : Nat) (hj : j < 16) :
    load16 (b + BitVec.ofNat 64 (2 * j)) m = lane16 (load256 b m) j := by
  have hin : 2 * j + 2 ≤ 32 := by omega
  -- The number of the two bytes is digit `j` of the number of the region in base `2 ^ 16`.
  have hdigit : load_nat (b + BitVec.ofNat 64 (2 * j)) 2 m =
      radix_digit 16 (load_nat b 32 m) j :=
    load_nat_eq_radix_digit_of_inside b 2 j 32 m hin
  -- The number of the lane is the same digit, of the number of the load of the region.
  have hlane : (lane16 (load256 b m) j).toNat = radix_digit 16 (load_nat b 32 m) j := by
    rw [toNat_bits_at_eq_radix_digit (load256 b m) 16 j, toNat_load256]
  -- The load of two bytes is the word of their number, and a word of 16 bits is the word of
  -- its number.
  show BitVec.ofNat 16 (load_nat (b + BitVec.ofNat 64 (2 * j)) 2 m) =
    lane16 (load256 b m) j
  rw [hdigit, ← hlane, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end FrodoAsm
