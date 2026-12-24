import TfCore.Funs
import TfCore.Loops
import Faest.Proof.Bits
import Standards.Fips202.Lemmas
/-! Bits and bytes, and the models of tf-core as steps. -/
namespace TfCore
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest tf_core
open Standards.Fips202 (SHAKE128 getElem_SPONGE)

@[simp] theorem bits_nil : bits [] = [] := rfl
theorem bits_cons (a : U8) (l : List U8) : bits (a :: l) = toBits a.bv ++ bits l := rfl
@[simp] theorem bits_append (a b : List U8) : bits (a ++ b) = bits a ++ bits b := by simp [bits]
@[simp] theorem length_bits (a : List U8) : (bits a).length = 8 * a.length := by
  induction a with
  | nil => rfl
  | cons a l ih => simp [bits_cons, ih]; omega
theorem bits_take (a : List U8) (n : Nat) : bits (a.take n) = (bits a).take (8 * n) := by
  by_cases h : n ≤ a.length
  · conv_rhs => rw [← List.take_append_drop n a, bits_append, List.take_left' (by simp [h])]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by simp; omega)]
theorem bits_drop (a : List U8) (n : Nat) : bits (a.drop n) = (bits a).drop (8 * n) := by
  by_cases h : n ≤ a.length
  · conv_rhs => rw [← List.take_append_drop n a, bits_append, List.drop_left' (by simp [h])]
  · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by simp; omega), bits_nil]
theorem bits_injective {a b : List U8} (h : bits a = bits b) : a = b := by
  have hl : a.length = b.length := by have := congrArg List.length h; simp at this; omega
  induction a generalizing b with
  | nil => exact (List.eq_nil_of_length_eq_zero hl.symm).symm
  | cons x a ih =>
    obtain _ | ⟨y, b⟩ := b
    · cases hl
    · obtain ⟨h1, h2⟩ := toBits_append_inj h
      rw [ih h2 (by simpa using hl), (UScalar.eq_equiv_bv_eq x y).2 h1]
theorem bits_bytes {n : Nat} {x : Bits} (h : 8 * n ≤ x.length) : bits (bytes n x) = x.take (8 * n) := by
  induction n with
  | zero => simp [bytes]
  | succ n ih =>
    have e : bytes (n + 1) x = bytes n x ++ [⟨ofBits 8 (x.drop (8 * n))⟩] := by simp [bytes, List.range_succ]
    rw [e, bits_append, ih (by omega), Nat.mul_succ, List.take_add]
    exact congrArg _ ((List.append_nil _).trans (toBits_ofBits_take (by simp; omega)))
theorem toBits_ofBits {n : Nat} {x : Bits} (h : n ≤ x.length) : toBits (ofBits n x) = x.take n :=
  toBits_ofBits_take h
theorem ofBits_toBits {n : Nat} (x : BitVec n) (y : Bits) : ofBits n (toBits x ++ y) = x := ofBits_toBits_append x y
theorem ofBits_take {n k : Nat} (x : Bits) (h : n ≤ k) : ofBits n (x.take k) = ofBits n x := Faest.ofBits_take n x h
theorem extract_ofBits {n s k : Nat} (x : Bits) (h : s + k ≤ n) :
    (ofBits n x).extractLsb' s k = ofBits k (x.drop s) := bv_ext fun i hi => by
  simp [-BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', hi, show s + i < n by omega]

theorem length_shake128 (x : Bits) (d : Nat) : (SHAKE128 x d).toList.length = d := Vector.length_toList
theorem take_shake128 (x : Bits) {d d' : Nat} (h : d ≤ d') : (SHAKE128 x d').toList.take d = (SHAKE128 x d).toList :=
  List.ext_getElem (by simpa) fun i _ hi => by
    have hi : i < d := by simpa using hi
    rw [List.getElem_take, Vector.getElem_toList, Vector.getElem_toList]
    exact (getElem_SPONGE _ _ 1344 _ d' (by decide) i _).trans (getElem_SPONGE _ _ 1344 _ d (by decide) i hi).symm
/-- Any longer output holds these bytes. -/
theorem bits_output (x : Bits) {start n d : Nat} (h : 8 * (start + n) ≤ d) :
    bits (output x start n) = ((SHAKE128 x d).toList.drop (8 * start)).take (8 * n) := by
  rw [output, bits_bytes (by simp [length_shake128]; omega), ← take_shake128 x h, List.drop_take, List.take_take]
  congr 1; omega

theorem getD_bits (l : List U8) (i : Nat) : (bits l).getD i false = Byte.testBit (l.map U8.bv)[i / 8]! (i % 8) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    by_cases h : i < 8
    · have := toBits_getD a.bv i
      simp_all [bits_cons, List.getElem?_append_left, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, BitVec.getLsbD]
      rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt h)
      have := ih j
      simp_all [bits_cons, List.getElem?_append_right]
theorem from_le {n : Nat} (l : List U8) (h) : (BitVec.fromLEBytes (l.map U8.bv)).cast h = ofBits n (bits l) :=
  bv_ext fun i hi => by
    rw [getLsbD_ofBits, getD_bits, ← BitVec.fromLEBytes_getElem!, BitVec.getElem!_eq_testBit_toNat]
    simp [hi, BitVec.getLsbD]
theorem to_le {n : Nat} (x : BitVec n) (h : n % 8 = 0) : bits (x.toLEBytes.map UScalar.mk) = toBits x := by
  rw [← Faest.toBits_ofBits (n := n) (l := bits _) (by simp; omega)]
  refine congrArg _ (bv_ext fun i hi => ?_)
  rw [getLsbD_ofBits, getD_bits, List.map_map, show U8.bv ∘ UScalar.mk = id from rfl, List.map_id,
    BitVec.toLEBytes_getElem!_testBit _ _ _ (by omega), Nat.div_add_mod, BitVec.getElem!_eq_testBit_toNat]
  simp [hi, BitVec.getLsbD]

theorem u16_from_le (a : Std.Array U8 2#usize) : (core.num.U16.from_le_bytes a).bv = ofBits 16 (bits a.val) :=
  from_le _ (by simp)
theorem u32_from_le (a : Std.Array U8 4#usize) : (core.num.U32.from_le_bytes a).bv = ofBits 32 (bits a.val) :=
  from_le _ (by simp)
theorem u64_from_le (a : Std.Array U8 8#usize) : (core.num.U64.from_le_bytes a).bv = ofBits 64 (bits a.val) :=
  from_le _ (by simp)
theorem u128_from_le (a : Std.Array U8 16#usize) : (core.num.U128.from_le_bytes a).bv = ofBits 128 (bits a.val) :=
  from_le _ (by simp)
theorem u16_to_le (x : U16) : bits (core.num.U16.to_le_bytes x).val = toBits x.bv := by
  simpa only [core.num.U16.to_le_bytes, Array.from_val] using to_le x.bv rfl
theorem u32_to_le (x : U32) : bits (core.num.U32.to_le_bytes x).val = toBits x.bv := by
  simpa only [core.num.U32.to_le_bytes, Array.from_val] using to_le x.bv rfl
theorem u64_to_le (x : U64) : bits (core.num.U64.to_le_bytes x).val = toBits x.bv := by
  simpa only [core.num.U64.to_le_bytes, Array.from_val] using to_le x.bv rfl

@[step] theorem zero_spec : gf128.Gf128.ZERO ⦃ y => y = 0 ⦄ := by simp [gf128.Gf128.ZERO]
@[step] theorem new_spec (x : U128) : gf128.Gf128.new x ⦃ y => y = ⟨x.bv⟩ ⦄ := by simp [gf128.Gf128.new]
@[step] theorem to_u128_spec (x : GF 128) : gf128.Gf128.to_u128 x ⦃ y => y.bv = x.val ⦄ := by
  simp [gf128.Gf128.to_u128]
@[step] theorem from_bytes_spec (a : Std.Array U8 16#usize) :
    gf128.Gf128.from_bytes a ⦃ y => y = ⟨ofBits 128 (bits a.val)⟩ ⦄ := by simp [gf128.Gf128.from_bytes]
@[step] theorem to_bytes_spec (x : GF 128) : gf128.Gf128.to_bytes x ⦃ a => bits a.val = toBits x.val ⦄ := by
  rw [gf128.Gf128.to_bytes, spec_ok]
  exact (congrArg bits (Array.from_val ..)).trans ((bits_bytes (by simp)).trans (List.take_of_length_le (by simp)))
@[step] theorem xor_spec (x y : GF 128) :
    gf128.Gf128.Insts.CoreOpsBitBitXorGf128Gf128.bitxor x y ⦃ z => z = x + y ⦄ := by
  simp [gf128.Gf128.Insts.CoreOpsBitBitXorGf128Gf128.bitxor]
@[step] theorem xor_assign_spec (x y : GF 128) :
    gf128.Gf128.Insts.CoreOpsBitBitXorAssignGf128.bitxor_assign x y ⦃ z => z = x + y ⦄ := by
  simp [gf128.Gf128.Insts.CoreOpsBitBitXorAssignGf128.bitxor_assign]

end TfCore
