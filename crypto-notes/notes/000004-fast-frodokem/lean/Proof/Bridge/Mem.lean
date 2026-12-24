import Isa.Run
import Proof.Model.Memory

/-! # Loads, stores and assignments in the two notations -/

namespace FrodoAsm.Bridge

open Isa Isa.Core

theorem readNat_eq (m : Mem) (a : W) (n : Nat) : m.readNat a n = load_nat a n m := rfl

/-- Word `i` of an access is that of the number that its bytes make. -/
theorem word_eq (m : Mem) (a : W) (size i : Nat) :
    m.word a size i = BitVec.ofNat 64 (load_nat a size m >>> (64 * i)) := by
  apply BitVec.eq_of_toNat_eq
  have lt := load_nat_lt a size m
  simp only [Mem.word, readNat_eq, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  by_cases h : 8 * i ≤ size
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have d := load_nat_add_div a (8 * i) k m
    rw [← Nat.mul_assoc] at d
    have e := load_nat_mod (a + BitVec.ofNat 64 (8 * i)) k 8 m
    rw [d, Nat.add_sub_cancel_left, Nat.min_comm, ← e, Nat.mod_mod]
  · rw [show size - 8 * i = 0 by omega, Nat.div_eq_of_lt]
    · rfl
    · exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega))

theorem word_zero (m : Mem) (a : W) (size : Nat) :
    m.word a size 0 = BitVec.ofNat 64 (load_nat a size m) := word_eq m a size 0

/-- A lane of a loaded vector. -/
theorem lane_load {n : Nat} (m : Mem) (a : W) (size l : Nat) (h : 64 * l + 64 ≤ n) :
    (BitVec.ofNat n (load_nat a size m)).extractLsb' (64 * l) 64 = m.word a size l := by
  rw [word_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, hk,
    show 64 * l + k < n by omega, decide_true, Bool.true_and]

/-- A store, from its bytes. -/
theorem write_eq (m : Mem) (a : W) {size n : Nat} {ws : List W}
    (h : ∀ j, j < size → byteOf ws j = BitVec.ofNat 8 (n >>> (8 * j))) :
    store_nat a size n m = m.write a size ws := by
  funext x
  unfold Mem.write store_nat
  split
  next c => rw [h _ c, ofNat_byte_digit]
  next => rfl

/-- A store, from the bits of its words. -/
theorem write_bits (m : Mem) (a : W) {size n : Nat} {ws : List W}
    (h : ∀ l k, k < 64 → 64 * l + k < 8 * size → (ws.getD l 0).getLsbD k = n.testBit (64 * l + k)) :
    store_nat a size n m = m.write a size ws := by
  refine write_eq m a fun j hj => BitVec.eq_of_getLsbD_eq fun k hk => ?_
  have := h (j / 8) (8 * (j % 8) + k) (by omega) (by omega)
  rw [show 64 * (j / 8) + (8 * (j % 8) + k) = 8 * j + k by omega] at this
  simp only [byteOf, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, ← this]
  rfl

/-- The store of a vector, from its lanes. -/
theorem write_lanes {n : Nat} (m : Mem) (a : W) {size : Nat} {ws : List W} (x : BitVec n)
    (h : ∀ l, 8 * l < size → ws.getD l 0 = x.extractLsb' (64 * l) 64) :
    store_nat a size x.toNat m = m.write a size ws :=
  write_bits m a fun l k hk hl => by
    rw [h l (by omega), BitVec.getLsbD_extractLsb', decide_eq_true hk, Bool.true_and]; rfl

theorem write_word (m : Mem) (a v : W) : store_nat a 8 v.toNat m = m.write a 8 [v] :=
  write_lanes m a v fun l h => by
    obtain rfl : l = 0 := by omega
    simp

/-! ## Assignments -/

theorem setAll_of_not_mem (reg : Loc → W) {z : List (Loc × W)} {l : Loc}
    (h : ∀ p ∈ z, p.1 ≠ l) : setAll reg z l = reg l := by
  induction z generalizing reg with
  | nil => rfl
  | cons p z ih =>
    rw [setAll, ih _ fun q hq => h q (.tail _ hq)]
    exact ite_eq_right (h p (.head _)).symm

theorem setAll_append (reg : Loc → W) (y z : List (Loc × W)) :
    setAll reg (y ++ z) = setAll (setAll reg y) z := by
  induction y generalizing reg with
  | nil => rfl
  | cons p y ih => exact ih _

/-! ## Flags as words -/

theorem ofBool_ne (b : Bool) : (W.ofBool b != 0#64) = b := by cases b <;> decide

theorem ext_bit (x : W) (i : Nat) : (x.ext i 1 != 0#64) = x.getLsbD i := by
  rw [Bool.eq_iff_iff]
  simp only [W.ext, bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.getLsbD,
    Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, decide_eq_true_eq]
  omega

theorem sval64 (x : W) : x.sval 64 = x.toInt := by
  simp only [W.sval, BitVec.toInt_eq_toNat_cond, Nat.mod_eq_of_lt x.isLt]

theorem ext_eq (x : W) (lo len : Nat) : x.ext lo len = (x.extractLsb' lo len).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [W.ext]

end FrodoAsm.Bridge
