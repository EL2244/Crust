import Proof.Model.Aes
import Proof.Standards.AesTables

/-!
# The rounds of AES and the AES instructions

The bytes of each transformation of a block, and the instructions of aarch64 as rounds.

`AESE` then `AESMC` is a round of the cipher of FIPS 197. `AESE` adds its second operand to the
state before it substitutes the bytes and shifts the rows, so a routine gives it the round key of
the round before, and adds the round key of the last round after the last `AESE`.
-/

namespace FrodoAsm

namespace Frodo

open Fips197 hiding word

/-! ## Bytes of a block -/

theorem byte_block (a : Nat → BitVec 8) {i : Nat} (hi : i < 16) : byte (block a) i = a i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
      i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  simp only [byte, block]
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;>
    (repeat rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]) <;>
    first
      | exact BitVec.extractLsb'_eq_self
      | (rw [BitVec.extractLsb'_append_eq_of_le (by decide)]; exact BitVec.extractLsb'_eq_self)

theorem block_ext {x y : BitVec 128} (h : ∀ i, i < 16 → byte x i = byte y i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have hb := congrArg (fun b => b.getLsbD (z % 8)) (h (z / 8) (by omega))
  have hm : z % 8 < 8 := by omega
  have hi : 8 * (z / 8) + z % 8 = z := by omega
  simpa only [byte, BitVec.getLsbD_extractLsb', hm, hi, decide_true, Bool.true_and] using hb

theorem byte_xor (x y : BitVec 128) (i : Nat) : byte (x ^^^ y) i = byte x i ^^^ byte y i :=
  BitVec.extractLsb'_xor

theorem byte_SUBBYTES (s : BitVec 128) {i : Nat} (hi : i < 16) :
    byte (SUBBYTES s) i = SBOX (byte s i) := by
  have h : i % 4 + 4 * (i / 4) = i := by omega
  rw [SUBBYTES, of_state, byte_block _ hi, state, h]

theorem byte_SHIFTROWS (s : BitVec 128) {i : Nat} (hi : i < 16) :
    byte (SHIFTROWS s) i = byte s (i % 4 + 4 * ((i / 4 + i % 4) % 4)) := by
  rw [SHIFTROWS, of_state, byte_block _ hi, state]

/-- A byte of `MIXCOLUMNS`, from the bytes of its column taken round from its own row. -/
theorem byte_MIXCOLUMNS (s : BitVec 128) {i : Nat} (hi : i < 16) :
    byte (MIXCOLUMNS s) i =
      mul 0x02 (byte s (i % 4 + 4 * (i / 4))) ^^^ mul 0x03 (byte s ((i + 1) % 4 + 4 * (i / 4))) ^^^
        byte s ((i + 2) % 4 + 4 * (i / 4)) ^^^ byte s ((i + 3) % 4 + 4 * (i / 4)) := by
  rw [MIXCOLUMNS, of_state, byte_block _ hi]
  have h : (i % 4 = 0 ∧ (i + 1) % 4 = 1 ∧ (i + 2) % 4 = 2 ∧ (i + 3) % 4 = 3) ∨
      (i % 4 = 1 ∧ (i + 1) % 4 = 2 ∧ (i + 2) % 4 = 3 ∧ (i + 3) % 4 = 0) ∨
      (i % 4 = 2 ∧ (i + 1) % 4 = 3 ∧ (i + 2) % 4 = 0 ∧ (i + 3) % 4 = 1) ∨
      (i % 4 = 3 ∧ (i + 1) % 4 = 0 ∧ (i + 2) % 4 = 1 ∧ (i + 3) % 4 = 2) := by omega
  rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
    simp only [h0, h1, h2, h3, state] <;> ac_rfl

end Frodo

/-! ## The instructions -/

open Fips197

/-- What `AESE` leaves: `ADDROUNDKEY` of its two operands, then `SUBBYTES` and `SHIFTROWS`. -/
theorem aese_eq (d n : BitVec 128) : aese d n = SHIFTROWS (SUBBYTES (ADDROUNDKEY d n)) := rfl

/-- What `AESMC` leaves: `MIXCOLUMNS`. -/
theorem aesmc_eq (n : BitVec 128) : aesmc n = MIXCOLUMNS n := rfl

/-- `AESE` then `AESMC`: a round of `CIPHER` (FIPS 197, Algorithm 1) from the `ADDROUNDKEY`
of the round before it to its own `MIXCOLUMNS`. -/
theorem aesmc_aese_eq (d n : BitVec 128) :
    aesmc (aese d n) = MIXCOLUMNS (SHIFTROWS (SUBBYTES (ADDROUNDKEY d n))) := rfl

end FrodoAsm
