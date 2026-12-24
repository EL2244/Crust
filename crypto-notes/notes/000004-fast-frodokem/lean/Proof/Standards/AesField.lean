import Proof.Model.Word
import Proof.Standards.Aes

/-!
# The multiplication of bytes of AES

The laws of `mul`, the product of GF(2⁸) in FIPS 197: it is linear in each factor, commutative
and associative with `{01}` as its unit, and a byte whose product with `b` is `{01}` is
`inverse b`, the 254th power of `b`.

The laws are proved without a run over all pairs of bytes, which the kernel is slow at. A law
that is linear in a byte holds of every byte where it holds of `{00}` and of the powers `{02}ⁱ`
with `i < 8`. `b²⁵⁶ = b` follows the same way, since squaring is linear.
-/

namespace FrodoAsm

/-- A term on both sides of a sum cancels. -/
theorem xor_xor_xor_cancel {n : Nat} (a b c : BitVec n) : (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ b := by
  rw [BitVec.xor_assoc, ← BitVec.xor_assoc c b c, BitVec.xor_comm c b, BitVec.xor_assoc b c c,
    BitVec.xor_self, BitVec.xor_zero]

/-- A property of the first 256 numbers as bytes is a property of every byte. -/
theorem forall_bv8 {P : BitVec 8 → Prop} (h : ∀ i < 256, P (BitVec.ofNat 8 i)) (b : BitVec 8) :
    P b := by
  have hb : P (BitVec.ofNat 8 b.toNat) := h b.toNat b.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb

namespace Fips197

/-- A sum with a term twice is the sum without it. -/
theorem xor_xor_cancel (a x : BitVec 8) : a ^^^ x ^^^ x = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- A sum of two bytes with a term where exactly one of two bits is set is the sum of each byte
with the term where its bit is set. -/
theorem xor_ite_bne (a b x : BitVec 8) (p q : Bool) :
    a ^^^ b ^^^ (if (p != q) = true then x else 0) =
      (a ^^^ if p = true then x else 0) ^^^ (b ^^^ if q = true then x else 0) := by
  cases p <;> cases q
  · -- Neither bit is set: no side has the term.
    show a ^^^ b ^^^ 0#8 = (a ^^^ 0#8) ^^^ (b ^^^ 0#8)
    rw [BitVec.xor_zero, BitVec.xor_zero, BitVec.xor_zero]
  · -- Only the second bit is set: the term is with `b`.
    show a ^^^ b ^^^ x = (a ^^^ 0#8) ^^^ (b ^^^ x)
    rw [BitVec.xor_zero, BitVec.xor_assoc]
  · -- Only the first bit is set: the term is with `a`.
    show a ^^^ b ^^^ x = (a ^^^ x) ^^^ (b ^^^ 0#8)
    rw [BitVec.xor_zero]
    ac_rfl
  · -- Both bits are set: the two terms cancel.
    show a ^^^ b ^^^ 0#8 = (a ^^^ x) ^^^ (b ^^^ x)
    rw [BitVec.xor_zero, xor_xor_xor_cancel]

/-! ## `XTIMES` is linear -/

theorem XTIMES_zero : XTIMES 0 = 0 := by decide

/-- `XTIMES` as a shift and a term of the bit that the shift drops. -/
theorem XTIMES_eq (b : BitVec 8) : XTIMES b = (b <<< 1) ^^^ (if b.getLsbD 7 then 0x1b else 0) := by
  rw [XTIMES]
  cases b.getLsbD 7 <;> simp

/-- `XTIMES` of a sum is the sum of `XTIMES` of its terms. -/
theorem XTIMES_xor (a b : BitVec 8) : XTIMES (a ^^^ b) = XTIMES a ^^^ XTIMES b := by
  simp only [XTIMES_eq, BitVec.getLsbD_xor, BitVec.shiftLeft_xor_distrib]
  exact xor_ite_bne _ _ _ _ _

theorem XTIMES_pow_succ (b : BitVec 8) (i : Nat) :
    XTIMES_pow b (i + 1) = XTIMES (XTIMES_pow b i) := rfl

theorem XTIMES_pow_xor (a b : BitVec 8) (i : Nat) :
    XTIMES_pow (a ^^^ b) i = XTIMES_pow a i ^^^ XTIMES_pow b i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [XTIMES_pow_succ, ih, XTIMES_xor]

theorem XTIMES_pow_XTIMES (b : BitVec 8) (i : Nat) :
    XTIMES_pow (XTIMES b) i = XTIMES (XTIMES_pow b i) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [XTIMES_pow_succ, ih]

/-- `j` applications of `XTIMES` after `i` are `i + j` applications. -/
theorem XTIMES_pow_add (b : BitVec 8) (i j : Nat) :
    XTIMES_pow (XTIMES_pow b i) j = XTIMES_pow b (i + j) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [← Nat.add_assoc, XTIMES_pow_succ, ih]

/-! ## The product is linear in each factor -/

theorem mul_aux_xor_left (a b c : BitVec 8) (n : Nat) :
    mul_aux (a ^^^ b) c n = mul_aux a c n ^^^ mul_aux b c n := by
  induction n with
  | zero => simp [mul_aux]
  | succ n ih =>
    simp only [mul_aux, ih, XTIMES_pow_xor]
    cases c.getLsbD n
    · -- Bit `n` of `c` is clear: neither side gains a term.
      simp only [Bool.false_eq_true, ite_false, BitVec.xor_zero, BitVec.ofNat_eq_ofNat]
    · -- Bit `n` of `c` is set: both sides gain the two products, in a different order.
      simp only [ite_true]
      ac_rfl

theorem mul_aux_xor_right (b c d : BitVec 8) (n : Nat) :
    mul_aux b (c ^^^ d) n = mul_aux b c n ^^^ mul_aux b d n := by
  induction n with
  | zero => simp [mul_aux]
  | succ n ih =>
    simp only [mul_aux, ih, BitVec.getLsbD_xor]
    exact xor_ite_bne _ _ _ _ _

theorem mul_aux_XTIMES_left (b c : BitVec 8) (n : Nat) :
    mul_aux (XTIMES b) c n = XTIMES (mul_aux b c n) := by
  induction n with
  | zero => exact XTIMES_zero.symm
  | succ n ih =>
    simp only [mul_aux, ih, XTIMES_xor, XTIMES_pow_XTIMES, apply_ite XTIMES,
      XTIMES_zero]

/-- The product distributes over a sum in its first factor (section 4.2). -/
theorem mul_xor_left (a b c : BitVec 8) : mul (a ^^^ b) c = mul a c ^^^ mul b c :=
  mul_aux_xor_left a b c 8

/-- The product distributes over a sum in its second factor (section 4.2). -/
theorem mul_xor_right (b c d : BitVec 8) : mul b (c ^^^ d) = mul b c ^^^ mul b d :=
  mul_aux_xor_right b c d 8

theorem mul_zero_left (c : BitVec 8) : mul 0 c = 0 := by
  simpa using mul_xor_left 0 0 c

theorem mul_zero_right (b : BitVec 8) : mul b 0 = 0 := by
  simpa using mul_xor_right b 0 0

theorem mul_one_right (b : BitVec 8) : mul b 1 = b := by
  simp [mul, mul_aux, XTIMES_pow]

/-- The product of `XTIMES` of a byte and a byte is `XTIMES` of the product. -/
theorem mul_XTIMES_left (b c : BitVec 8) : mul (XTIMES b) c = XTIMES (mul b c) :=
  mul_aux_XTIMES_left b c 8

/-- The product of `i` applications of `XTIMES` to a byte and a byte is `i` applications to
the product. -/
theorem mul_XTIMES_pow_left (b c : BitVec 8) (i : Nat) :
    mul (XTIMES_pow b i) c = XTIMES_pow (mul b c) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [XTIMES_pow_succ, mul_XTIMES_left, ih]

/-! ## A linear law holds where it holds of the powers of `{02}` -/

/-- The sum of the powers of `{02}` for the bits of `b` below the `n`th. -/
private def bits (b : BitVec 8) : Nat → BitVec 8
  | 0 => 0
  | n + 1 => bits b n ^^^ (if b.getLsbD n then XTIMES_pow 1 n else 0)

/-- A byte is the sum of the powers of `{02}` for its eight bits. The kernel evaluates the sum
at each byte. -/
private theorem bits_eq (b : BitVec 8) : bits b 8 = b := by
  revert b
  exact forall_bv8 (by decide +kernel)

/-- A property of `{00}` and of each of the eight powers of `{02}` below the eighth that the
sum of two bytes has where both have it is a property of every byte. -/
theorem byte_induction {motive : BitVec 8 → Prop} (zero : motive 0)
    (pow : ∀ i < 8, motive (XTIMES_pow 1 i))
    (xor : ∀ a b, motive a → motive b → motive (a ^^^ b)) (b : BitVec 8) : motive b := by
  have h : ∀ n ≤ 8, motive (bits b n) := by
    intro n hn
    induction n with
    | zero => exact zero
    | succ n ih =>
      -- The sum of the bits below the `n`th, and the term of the `n`th.
      refine xor _ _ (ih (Nat.le_of_succ_le hn)) ?_
      cases b.getLsbD n
      · -- The bit is clear: the term is `{00}`.
        exact zero
      · -- The bit is set: the term is the `n`th power.
        exact pow n hn
  have h8 : motive (bits b 8) := h 8 (Nat.le_refl 8)
  rwa [bits_eq] at h8

/-! ## The product is commutative and associative -/

/-- `{01}` is the unit of the product, on the left. The kernel evaluates the product of
`{01}` and each of the eight powers of `{02}`. -/
theorem mul_one_left (c : BitVec 8) : mul 1 c = c := by
  induction c using byte_induction with
  | zero => exact mul_zero_right 1
  | pow i hi =>
    revert i
    decide +kernel
  | xor a b ha hb => rw [mul_xor_right, ha, hb]

/-- The product is commutative (section 4.2). -/
theorem mul_comm (b c : BitVec 8) : mul b c = mul c b := by
  induction b using byte_induction generalizing c with
  | zero => rw [mul_zero_left, mul_zero_right]
  | pow i _ =>
    induction c using byte_induction with
    | zero => rw [mul_zero_left, mul_zero_right]
    | pow j _ =>
      -- Both products are `{02}` to the power `i + j`.
      rw [mul_XTIMES_pow_left, mul_XTIMES_pow_left, mul_one_left, mul_one_left,
        XTIMES_pow_add, XTIMES_pow_add, Nat.add_comm]
    | xor x y hx hy => rw [mul_xor_right, mul_xor_left, hx, hy]
  | xor x y hx hy => rw [mul_xor_left, mul_xor_right, hx, hy]

/-- The product is associative (section 4.2). -/
theorem mul_assoc (a b c : BitVec 8) : mul (mul a b) c = mul a (mul b c) := by
  induction a using byte_induction with
  | zero => rw [mul_zero_left, mul_zero_left, mul_zero_left]
  | pow i _ =>
    -- Both sides are `i` applications of `XTIMES` to the product of `b` and `c`.
    rw [mul_XTIMES_pow_left, mul_XTIMES_pow_left, mul_XTIMES_pow_left,
      mul_one_left, mul_one_left]
  | xor x y hx hy => rw [mul_xor_left, mul_xor_left, mul_xor_left, hx, hy]

/-! ## Powers -/

theorem pow_zero (b : BitVec 8) : pow b 0 = 1 := rfl

theorem pow_succ (b : BitVec 8) (n : Nat) : pow b (n + 1) = mul (pow b n) b :=
  rfl

theorem pow_one (b : BitVec 8) : pow b 1 = b := mul_one_left b

/-- The power of a sum of exponents is the product of the powers. -/
theorem pow_add (b : BitVec 8) (m n : Nat) : pow b (m + n) = mul (pow b m) (pow b n) := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one_right]
  | succ n ih => rw [← Nat.add_assoc, pow_succ, ih, pow_succ, mul_assoc]

/-- `b` squared `k` times. -/
private def sq_iter (b : BitVec 8) : Nat → BitVec 8
  | 0 => b
  | k + 1 => mul (sq_iter b k) (sq_iter b k)

private theorem sq_iter_succ (b : BitVec 8) (k : Nat) :
    sq_iter b (k + 1) = mul (sq_iter b k) (sq_iter b k) := rfl

/-- The square of a sum is the sum of the squares: the two products of one term and the
other are equal, and their sum is `{00}`. -/
theorem sq_xor (a b : BitVec 8) : mul (a ^^^ b) (a ^^^ b) = mul a a ^^^ mul b b := by
  rw [mul_xor_left, mul_xor_right, mul_xor_right, mul_comm b a,
    ← BitVec.xor_assoc, xor_xor_cancel]

private theorem sq_iter_xor (a b : BitVec 8) (k : Nat) :
    sq_iter (a ^^^ b) k = sq_iter a k ^^^ sq_iter b k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sq_iter_succ, ih, sq_xor]

/-- `k` squarings of a byte are its `2 ^ k`th power. -/
private theorem sq_iter_eq_pow (b : BitVec 8) (k : Nat) : sq_iter b k = pow b (2 ^ k) := by
  induction k with
  | zero => exact (pow_one b).symm
  | succ k ih => rw [sq_iter_succ, ih, Nat.pow_succ, Nat.mul_two, pow_add]

/-- `b²⁵⁶ = b`. Eight squarings are linear, so it is enough that `{00}` and each of the eight
powers of `{02}` is its own 256th power, which the kernel evaluates. -/
theorem pow_256 (b : BitVec 8) : pow b 256 = b := by
  rw [show 256 = 2 ^ 8 from rfl, ← sq_iter_eq_pow]
  induction b using byte_induction with
  | zero => decide +kernel
  | pow i hi =>
    revert i
    decide +kernel
  | xor a b ha hb => rw [sq_iter_xor, ha, hb]

/-- A byte whose product with `b` is `{01}` is the 254th power of `b`, which is the inverse
of `b` as FIPS 197 computes it (4.11). -/
theorem inverse_unique (b c : BitVec 8) (h : mul b c = 1) : inverse b = c := by
  have h256 : mul (pow b 254) (mul b b) = b := by
    have hb : pow b (254 + 2) = b := pow_256 b
    have h2 : pow b 2 = mul b b := by
      show pow b (1 + 1) = mul b b
      rw [pow_succ, pow_one]
    rwa [pow_add, h2] at hb
  have hcc : mul (mul b b) (mul c c) = 1 := by
    rw [mul_assoc, ← mul_assoc b c c, h, mul_one_left, h]
  -- `b²⁵⁴` is itself times `b² c²`, which is `b²⁵⁶ c²`, which is `b c²`.
  calc inverse b
      = mul (pow b 254) (mul (mul b b) (mul c c)) := by
        rw [inverse, hcc, mul_one_right]
    _ = mul b (mul c c) := by rw [← mul_assoc, h256]
    _ = c := by rw [← mul_assoc, h, mul_one_left]

end Fips197

end FrodoAsm
