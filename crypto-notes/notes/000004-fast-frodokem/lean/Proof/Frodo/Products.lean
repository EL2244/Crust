import Proof.Frodo.Sums
import Proof.Standards.AesField

/-!
# Products of words of 16 bits from narrower products

`SDOT` adds products of bytes in 32 bits, of which the low 16 count: an entry of the matrix is its
two bytes, and a small factor is its low byte with its sign.
-/

namespace FrodoAsm.Frodo

/-! ## The low 16 bits of a word of 32 -/

theorem bits_at_zero_16 (x : BitVec 32) : (bits_at x 0 16 : BitVec 16) = x.setWidth 16 := by
  rw [bits_at, BitVec.setWidth_eq, BitVec.setWidth_eq_extractLsb' (by decide)]

theorem lo_add (x y : BitVec 32) : (x + y).setWidth 16 = x.setWidth 16 + y.setWidth 16 :=
  BitVec.setWidth_add x y (by decide)

theorem lo_mul (x y : BitVec 32) : (x * y).setWidth 16 = x.setWidth 16 * y.setWidth 16 :=
  BitVec.setWidth_mul x y (by decide)

theorem lo_shiftLeft (x : BitVec 32) (s : Nat) : (x <<< s).setWidth 16 = x.setWidth 16 <<< s :=
  BitVec.setWidth_shiftLeft_of_le (by decide)

theorem lo_bsum (n : Nat) (f : Nat → BitVec 32) :
    (bsum n f).setWidth 16 = bsum n fun k => (f k).setWidth 16 :=
  setWidth_bsum (by decide) n f

theorem lo_ofInt (v : Int) : (BitVec.ofInt 32 v).setWidth 16 = BitVec.ofInt 16 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  show (v % 4294967296).toNat % 65536 = (v % 65536).toNat
  omega

theorem lo_signExtend {n : Nat} (x : BitVec n) : (x.signExtend 32).setWidth 16 = x.signExtend 16 :=
  lo_ofInt x.toInt

/-! ## The bytes of an entry -/

abbrev lo8 (a : BitVec 16) : BitVec 8 := a.extractLsb' 0 8

abbrev hi8 (a : BitVec 16) : BitVec 8 := a.extractLsb' 8 8

theorem lo8_w16 (m : List (BitVec 8)) (i : Nat) : lo8 (w16 m i) = nth (2 * i) m :=
  BitVec.extractLsb'_append_eq_right

/-- A word from its two bytes, both without a sign. -/
theorem split_uu (a : BitVec 16) : a = (lo8 a).setWidth 16 + 256#16 * (hi8 a).setWidth 16 := by
  apply BitVec.eq_of_toNat_eq
  have h := a.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The sign of a byte does not show in 256 times the byte. -/
theorem mul256_signExtend (b : BitVec 8) : 256#16 * b.signExtend 16 = 256#16 * b.setWidth 16 := by
  revert b
  exact forall_bv8 (by decide +kernel)

/-- A byte with its top bit flipped, read with its sign, is 128 less than the byte. -/
theorem signExtend_xor_80 (b : BitVec 8) :
    (b ^^^ 0x80#8).signExtend 16 + 128#16 = b.setWidth 16 := by
  revert b
  exact forall_bv8 (by decide +kernel)

/-- A word from its low byte without a sign and its high byte with one. -/
theorem split_us (a : BitVec 16) : a = (lo8 a).setWidth 16 + 256#16 * (hi8 a).signExtend 16 := by
  rw [mul256_signExtend]
  exact split_uu a

/-- A word from two signed bytes, the low one with its top bit flipped. -/
theorem split_ss (a : BitVec 16) :
    a = (lo8 a ^^^ 0x80#8).signExtend 16 + 128#16 + 256#16 * (hi8 a).signExtend 16 := by
  rw [signExtend_xor_80]
  exact split_us a

/-- The low byte of `a + 128`, with its top bit flipped, is the low byte of `a`. -/
theorem lo8_add_128 (a : BitVec 16) : lo8 (a + 128#16) ^^^ 0x80#8 = lo8 a := by
  have h : ∀ b : BitVec 8, (b + 128#8) ^^^ 0x80#8 = b := forall_bv8 (by decide +kernel)
  rw [lo8, BitVec.extractLsb'_add (by decide)]
  exact h _

/-- A word from its low byte and the high byte of `a + 128`, both signed. -/
theorem split_round (a : BitVec 16) :
    a = (lo8 a).signExtend 16 + 256#16 * (hi8 (a + 128#16)).signExtend 16 := by
  have h := split_ss (a + 128#16)
  rw [lo8_add_128, BitVec.add_assoc, BitVec.add_comm 128#16, ← BitVec.add_assoc] at h
  exact (BitVec.add_left_inj 128#16).mp h

theorem shiftLeft_eight (x : BitVec 16) : x <<< 8 = 256#16 * x := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
  rfl

theorem shiftLeft_seven (x : BitVec 16) : x <<< 7 = 128#16 * x := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_comm]
  rfl

/-! ## A small factor -/

/-- A word that is its low byte with its sign. -/
def fits8 (s : BitVec 16) : Prop := (lo8 s).signExtend 16 = s

/-- A small word is its low byte with its sign. -/
theorem fits8_of_small {s : BitVec 16} (h : small (s.toNat : Int)) : fits8 s := by
  have hlo : ∀ i, i < 13 → (lo8 (BitVec.ofNat 16 i)).signExtend 16 = BitVec.ofNat 16 i := by
    decide +kernel
  have hhi : ∀ i, i < 12 →
      (lo8 (BitVec.ofNat 16 (65524 + i))).signExtend 16 = BitVec.ofNat 16 (65524 + i) := by
    decide +kernel
  have hs : BitVec.ofNat 16 s.toNat = s := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlt := s.isLt
  rcases h with h | h
  · -- From 0 to 12.
    have := hlo s.toNat (by omega)
    rwa [hs] at this
  · -- From -12 to -1.
    have := hhi (s.toNat - 65524) (by omega)
    rwa [show 65524 + (s.toNat - 65524) = s.toNat by omega, hs] at this

/-- An entry of an array of small words is its low byte with its sign. -/
theorem fits8_of_all_small {m : List (BitVec 8)} (h : all_small m) {i : Nat}
    (hi : i < m.length / 2) : fits8 (w16 m i) :=
  fits8_of_small (word_eq m i ▸ h i hi)

/-! ## A product from products of bytes -/

/-- The signed product of two bytes in 32 bits, a term of `SDOT`. -/
abbrev mul_ss (x y : BitVec 8) : BitVec 32 := x.signExtend 32 * y.signExtend 32

theorem ofInt_mul_ss (x y : BitVec 8) : BitVec.ofInt 32 (x.toInt * y.toInt) = mul_ss x y :=
  BitVec.ofInt_mul _ _

/-- The four products of `SDOT`. -/
theorem ofInt_sdot4 (x0 x1 x2 x3 y0 y1 y2 y3 : BitVec 8) :
    BitVec.ofInt 32
      (x0.toInt * y0.toInt + x1.toInt * y1.toInt +
        x2.toInt * y2.toInt + x3.toInt * y3.toInt) =
      mul_ss x0 y0 + mul_ss x1 y1 + mul_ss x2 y2 + mul_ss x3 y3 := by
  simp only [BitVec.ofInt_add, ofInt_mul_ss]

/-- The sum of the low products and that of the high ones shifted left in 32 bits. -/
theorem lo_add_shiftLeft_eight (l h : BitVec 32) :
    (l + h <<< 8).setWidth 16 = l.setWidth 16 + 256#16 * h.setWidth 16 := by
  rw [lo_add, lo_shiftLeft, shiftLeft_eight]

/-- A product by a small factor from two signed products of bytes and 128 times the factor. -/
theorem mul_split_ss (a : BitVec 16) {s : BitVec 16} (hs : fits8 s) :
    a * s = (mul_ss (lo8 a ^^^ 0x80#8) (lo8 s)).setWidth 16 +
      256#16 * (mul_ss (hi8 a) (lo8 s)).setWidth 16 + 128#16 * s := by
  rw [lo_mul, lo_mul, lo_signExtend, lo_signExtend, lo_signExtend, hs]
  conv => lhs; rw [split_ss a]
  simp only [BitVec.add_mul, BitVec.mul_assoc]
  ac_rfl

/-- A sum of products by small factors from two sums of signed products of bytes in 32 bits and
128 times the sum of the factors. -/
theorem dot_split_ss (n : Nat) (a s : Nat → BitVec 16) (hs : ∀ k, k < n → fits8 (s k)) :
    bsum n (fun k => a k * s k) =
      (bsum n fun k => mul_ss (lo8 (a k) ^^^ 0x80#8) (lo8 (s k))).setWidth 16 +
        256#16 * (bsum n fun k => mul_ss (hi8 (a k)) (lo8 (s k))).setWidth 16 +
        128#16 * bsum n s := by
  rw [lo_bsum, lo_bsum, mul_bsum, mul_bsum, ← bsum_add_distrib, ← bsum_add_distrib]
  exact bsum_congr fun k hk => mul_split_ss (a k) (hs k hk)

end FrodoAsm.Frodo
