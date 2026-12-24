import Isa.Run
import Proof.Standards.AesRound

/-! # The AES functions of the two models -/

namespace FrodoAsm.Bridge

open Isa Isa.Core
open Fips197 (SBOX SUBBYTES SHIFTROWS MIXCOLUMNS)

theorem all_bytes {P : BitVec 8 → Prop} (h : ∀ i : Fin 256, P (BitVec.ofFin i)) (b : BitVec 8) : P b :=
  h b.toFin

theorem sub_byte_eq (b : BitVec 8) : (SBOX b).toNat = GF8.sbox b.toNat := by
  rw [Fips197.SBOX_eq_table]; revert b; exact all_bytes (by decide +kernel)

theorem mul01_eq (b : BitVec 8) : b.toNat = GF8.mul 1 b.toNat := by
  revert b; exact all_bytes (by decide +kernel)

theorem mul02_eq (b : BitVec 8) : (Fips197.mul 0x02 b).toNat = GF8.mul 2 b.toNat := by
  revert b; exact all_bytes (by decide +kernel)

theorem mul03_eq (b : BitVec 8) : (Fips197.mul 0x03 b).toNat = GF8.mul 3 b.toNat := by
  revert b; exact all_bytes (by decide +kernel)

/-- A field of 32 bits from its bytes. -/
theorem four_bytes {n : Nat} (x : BitVec n) (p : Nat) :
    (x.extractLsb' p 32).toNat =
      (x.extractLsb' p 8).toNat <<< 0 ||| (x.extractLsb' (p + 8) 8).toNat <<< 8 |||
        (x.extractLsb' (p + 16) 8).toNat <<< 16 ||| (x.extractLsb' (p + 24) 8).toNat <<< 24 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8 <;> by_cases h2 : i < 16 <;> by_cases h3 : i < 24 <;> by_cases h4 : i < 32 <;>
    (try omega) <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.false_and, Bool.and_false,
      Bool.or_false, Bool.false_or, ge_iff_le] <;> congr 1 <;> omega

theorem byte_of_column {n : Nat} (x : BitVec n) (p k : Nat) (hk : k < 4) :
    (x.extractLsb' p 32).toNat >>> (8 * k) % 256 = (x.extractLsb' (p + 8 * k) 8).toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show 256 = 2 ^ 8 from rfl]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  by_cases h : i < 8
  · simp [h, show 8 * k + i < 32 by omega, Nat.add_assoc]
  · simp [h]

/-- A column of `MIXCOLUMNS`. -/
theorem mix_column (v : BitVec 128) (j : Nat) (hj : j < 4) :
    ((MIXCOLUMNS v).extractLsb' (32 * j) 32).toNat =
      GF8.mix 2 3 1 1 (v.extractLsb' (32 * j) 32).toNat := by
  have b (r) (hr : r < 4) : (MIXCOLUMNS v).extractLsb' (32 * j + 8 * r) 8 =
      Fips197.mul 0x02 (v.extractLsb' (32 * j + 8 * r) 8) ^^^
        Fips197.mul 0x03 (v.extractLsb' (32 * j + 8 * ((r + 1) % 4)) 8) ^^^
        v.extractLsb' (32 * j + 8 * ((r + 2) % 4)) 8 ^^^
        v.extractLsb' (32 * j + 8 * ((r + 3) % 4)) 8 := by
    have h := Frodo.byte_MIXCOLUMNS v (i := 4 * j + r) (by omega)
    simp only [Fips197.byte] at h
    rw [show 32 * j + 8 * r = 8 * (4 * j + r) by omega, h]
    congr 3 <;> (try congr 1) <;> (try congr 1) <;> omega
  rw [four_bytes]
  simp only [GF8.mix, Nat.reduceAdd, Nat.reduceMod, byte_of_column v _ 0 (by decide),
    byte_of_column v _ 1 (by decide), byte_of_column v _ 2 (by decide),
    byte_of_column v _ 3 (by decide), ← mul01_eq, ← mul02_eq, ← mul03_eq, ← BitVec.toNat_xor]
  exact congr (congrArg _ (congr (congrArg _ (congr (congrArg _ (by rw [← b 0 (by decide)]; rfl))
    (by rw [← b 1 (by decide)]))) (by rw [← b 2 (by decide)]))) (by rw [← b 3 (by decide)])

theorem mix_column_eval (v : BitVec 128) (j : Nat) (hj : j < 4) (y z : W) :
    Op.eval (.mixColumn false) ((v.extractLsb' (32 * j) 32).setWidth 64) y z =
      ((MIXCOLUMNS v).extractLsb' (32 * j) 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have := (v.extractLsb' (32 * j) 32).isLt
  rw [BitVec.toNat_setWidth, mix_column v j hj]
  simp only [Op.eval, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans this (by decide))]

theorem byte_sub_shift (v : BitVec 128) (c r : Nat) (hc : c < 4) (hr : r < 4) :
    (SHIFTROWS (SUBBYTES v)).extractLsb' (32 * c + 8 * r) 8 =
      SBOX (v.extractLsb' (8 * (4 * ((c + r) % 4) + r)) 8) := by
  have h := Frodo.byte_SHIFTROWS (SUBBYTES v) (i := 4 * c + r) (by omega)
  rw [Frodo.byte_SUBBYTES _ (by omega)] at h
  simp only [Fips197.byte] at h
  rw [show 32 * c + 8 * r = 8 * (4 * c + r) by omega, h]
  congr 2; omega

/-- A column after `SUBBYTES` and `SHIFTROWS`, from expressions for the bytes of a block. -/
theorem aes_column_eval {sym nx reg ld} (v : BitVec 128) (byte : Nat → E)
    (h : ∀ k < 16, (byte k).eval sym nx reg ld = (v.extractLsb' (8 * k) 8).setWidth 64)
    (c : Nat) (hc : c < 4) :
    (E.aesColumn false byte c).eval sym nx reg ld =
      ((SHIFTROWS (SUBBYTES v)).extractLsb' (32 * c) 32).setWidth 64 := by
  have row (r) (hr : r < 4) : (E.op1 (.sbox false) (byte (4 * ((c + r) % 4) + r))).eval sym nx reg ld =
      ((SHIFTROWS (SUBBYTES v)).extractLsb' (32 * c + 8 * r) 8).setWidth 64 := by
    rw [byte_sub_shift v c r hc hr, E.op1, E.eval, h _ (by omega)]
    generalize v.extractLsb' _ 8 = b
    apply BitVec.eq_of_toNat_eq
    have := b.isLt
    simp only [Op.eval, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat, BitVec.toNat_setWidth, sub_byte_eq]
    rw [show b.toNat % 2 ^ 64 % 256 = b.toNat by omega]
  have sh (a : E) (k) (hk : k < 64) : (a.shl k).eval sym nx reg ld = a.eval sym nx reg ld <<< k := by
    simp [E.shl, E.op2, E.nat, E.eval, Src.eval, Op.eval, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), hk]
  have or (a b : E) : (a.or b).eval sym nx reg ld = a.eval sym nx reg ld ||| b.eval sym nx reg ld := rfl
  simp (disch := omega) only [E.aesColumn, Bool.false_eq_true, ite_false, or, sh, row]
  generalize SHIFTROWS _ = x
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8 <;> by_cases h2 : i < 16 <;> by_cases h3 : i < 24 <;> by_cases h4 : i < 32 <;>
    (try omega) <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.true_and, Bool.false_and, Bool.and_false,
      Bool.or_false, Bool.false_or, Bool.not_true, Bool.not_false] <;> congr 1 <;> omega

end FrodoAsm.Bridge
