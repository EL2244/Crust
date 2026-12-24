import Proof.Standards.AesField
import Standards.Fips197.Lemmas

/-!
# The S-box as a table

`Proof/Standards/Aes.lean` defines the S-box by the arithmetic of GF(2⁸). This file proves that
its values are Table 4 of FIPS 197, as note 000014 transcribes it, and gives `SUBBYTES` and
`MIXCOLUMNS` in a form that the kernel evaluates quickly.

The S-box is the affine map of the inverse of a byte, and the kernel is slow at the 254
products of an inverse. The table gives a candidate for the inverse of a byte, the inverse of
the affine map at the value of the table. The kernel evaluates the product of each byte other
than `{00}` and its candidate, 255 products that are each `{01}`, and `inverse_unique` is that
such a byte is the inverse.
-/

namespace FrodoAsm.Fips197

open Standards.Fips197 (lookup table4)

/-! ## The S-box

`forall_bv8 (by decide +kernel)` proves an equation of every byte: the kernel evaluates it at
each of the 256 bytes. -/

/-- The inverse of the affine map: `tᵢ = b₍ᵢ₊₂₎ ⊕ b₍ᵢ₊₅₎ ⊕ b₍ᵢ₊₇₎ ⊕ dᵢ`, the indices modulo 8
and `d = {05}`. -/
def inv_affine (b : BitVec 8) : BitVec 8 :=
  BitVec.rotateRight b 2 ^^^ BitVec.rotateRight b 5 ^^^ BitVec.rotateRight b 7 ^^^ 0x05

/-- The affine map of the S-box takes the value of `inv_affine` at a byte to the byte. -/
theorem affine_inv_affine (t : BitVec 8) : affine (inv_affine t) = t := by
  revert t
  exact forall_bv8 (by decide +kernel)

-- The statement at a byte is an implication, and `decide` goes deeper through the instance of
-- 256 of them than the default of 512.
set_option maxRecDepth 4000 in
/-- The product of a byte other than `{00}` and the inverse of the affine map at the value of
the table is `{01}`. -/
theorem mul_inv_affine_table (b : BitVec 8) (h : b ≠ 0) :
    mul b (inv_affine (lookup table4 b)) = 1 := by
  revert b
  exact forall_bv8 (P := fun b => b ≠ 0 → mul b (inv_affine (lookup table4 b)) = 1)
    (by decide +kernel)

/-- The inverse of a byte other than `{00}` is the inverse of the affine map at the value of
the table. -/
theorem inverse_eq_table (b : BitVec 8) (h : b ≠ 0) :
    inverse b = inv_affine (lookup table4 b) :=
  inverse_unique b _ (mul_inv_affine_table b h)

/-- The product of a byte other than `{00}` and its inverse is `{01}` (4.10). -/
theorem mul_inverse (b : BitVec 8) (h : b ≠ 0) : mul b (inverse b) = 1 := by
  rw [inverse_eq_table b h]
  exact mul_inv_affine_table b h

/-- `SBOX` is Table 4 of FIPS 197. -/
theorem SBOX_eq_table (b : BitVec 8) : SBOX b = lookup table4 b := by
  rw [SBOX]
  by_cases h : b = 0
  · -- `{00}`: the kernel evaluates the affine map at `{00}` and the table at `{00}`.
    subst h
    decide +kernel
  · -- Any other byte: its inverse is the candidate that the table gives.
    rw [ite_eq_right h, inverse_eq_table b h, affine_inv_affine]

/-! ## The products of a byte and a constant

A product by a constant is a sum of applications of `XTIMES` to the byte, one term for each
bit of the constant. -/

/-- The product of `{02}` and a byte as applications of `XTIMES` to the byte. -/
theorem mul_02 (b : BitVec 8) : mul 0x02 b = XTIMES b := by
  rw [mul_comm]
  simp [mul, mul_aux, XTIMES_pow]

/-- The product of `{03}` and a byte as applications of `XTIMES` to the byte. -/
theorem mul_03 (b : BitVec 8) : mul 0x03 b = b ^^^ XTIMES b := by
  rw [mul_comm]
  simp [mul, mul_aux, XTIMES_pow]

/-! ## The transformations in a form that the kernel evaluates quickly -/

/-- The entry of Table 4 for each byte of the state. -/
def sub_by_table (s : BitVec 128) : BitVec 128 :=
  of_state fun r c => lookup table4 (state s r c)

/-- The mix of the columns with one `XTIMES` for each byte: `{02} • a ⊕ {03} • b` is
`XTIMES (a ⊕ b) ⊕ b`. -/
def mix_by_xtimes (s : BitVec 128) : BitVec 128 :=
  of_state fun r c =>
    XTIMES (state s r c ^^^ state s ((r + 1) % 4) c) ^^^ state s ((r + 1) % 4) c ^^^
      state s ((r + 2) % 4) c ^^^ state s ((r + 3) % 4) c

theorem SUBBYTES_eq_table (s : BitVec 128) : SUBBYTES s = sub_by_table s := by
  simp only [SUBBYTES, sub_by_table, SBOX_eq_table]

/-- Byte by byte, the two sides are sums of the same terms in another order. -/
theorem MIXCOLUMNS_eq_xtimes (s : BitVec 128) : MIXCOLUMNS s = mix_by_xtimes s := by
  simp only [MIXCOLUMNS, mix_by_xtimes, of_state, block, mul_02, mul_03, XTIMES_xor,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod]
  ac_rfl

end FrodoAsm.Fips197
