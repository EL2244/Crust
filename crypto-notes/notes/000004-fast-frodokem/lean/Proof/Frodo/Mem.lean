import Proof.Frodo.Sponge
import Proof.Model.Memory

/-!
# Arrays of bytes in a memory

The contracts read an array as the list of its bytes, `load_list a len m`, and a routine loads
words. The lemmas give an entry, a word of eight bytes and a block of such a list as a load, a field
of a wide load as a narrower load, and a load beside a store. `load n k a m` is the word of `n`
bits of the `k` bytes from `a`, which each of `load16` to `load512` is by definition.
-/

namespace FrodoAsm.Frodo

open Keccak

abbrev load (n k : Nat) (a : BitVec 64) (m : Memory) : BitVec n :=
  BitVec.ofNat n (load_nat a k m)

/-- A bit of the number of `k` bytes. -/
theorem testBit_load_nat (a : BitVec 64) (m : Memory) {k z : Nat} (hz : z < 8 * k) :
    (load_nat a k m).testBit z = (m (a + BitVec.ofNat 64 (z / 8))).getLsbD (z % 8) := by
  have h := load_nat_of_inside a (z / 8) 1 k m (by omega)
  rw [load_nat_succ, load_nat_zero, BitVec.add_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero,
    Nat.one_mul] at h
  have hlt : z % 8 < 8 * 1 := by omega
  have hsum : z % 8 + 8 * (z / 8) = z := by omega
  rw [BitVec.getLsbD, h, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hsum,
    decide_eq_true hlt, Bool.true_and]

theorem getLsbD_load {n k : Nat} (a : BitVec 64) (m : Memory) {z : Nat} (hn : z < n)
    (hz : z < 8 * k) :
    (load n k a m).getLsbD z = (m (a + BitVec.ofNat 64 (z / 8))).getLsbD (z % 8) := by
  rw [load, BitVec.getLsbD_ofNat, decide_eq_true hn, Bool.true_and, testBit_load_nat a m hz]

/-- The field of `k` bytes at byte `off` of a load is the load of those bytes. -/
theorem extract_load {N K n k : Nat} (a : BitVec 64) (m : Memory) (off : Nat) (hN : N = 8 * K)
    (hn : n = 8 * k) (h : off + k ≤ K) :
    (load N K a m).extractLsb' (8 * off) n = load n k (a + BitVec.ofNat 64 off) m := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have h1 : (8 * off + z) / 8 = off + z / 8 := by omega
  have h2 : (8 * off + z) % 8 = z % 8 := by omega
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hz, Bool.true_and,
    getLsbD_load a m (by omega) (by omega), getLsbD_load _ m hz (by omega),
    Arm.add_ofNat_add_ofNat, h1, h2]

/-- A load at an offset of an address, outside a store at another offset of it. -/
theorem load_write_outside {n k K v : Nat} (a : BitVec 64) (m : Memory) {i j : Nat}
    (h : i + k ≤ j ∨ j + K ≤ i) (hi : i + k ≤ 2 ^ 64) (hj : j + K ≤ 2 ^ 64) :
    load n k (a + BitVec.ofNat 64 i) (store_nat (a + BitVec.ofNat 64 j) K v m) =
      load n k (a + BitVec.ofNat 64 i) m := by
  rw [load, load_store_nat_of_no_overlap]
  rcases h with h | h
  · exact no_overlap_of_offsets_le h hj
  · exact no_overlap_symm (no_overlap_of_offsets_le h hi)

theorem nth_load_list (a : BitVec 64) (m : Memory) {len i : Nat} (hi : i < len) :
    nth i (load_list a len m) = m (a + BitVec.ofNat 64 i) := by
  rw [load_list_range, nth_map_range _ hi]

/-- An entry of an array of 16-bit words is a load of two bytes. -/
theorem w16_load_list (a : BitVec 64) (m : Memory) {len i : Nat} (hi : 2 * i + 2 ≤ len) :
    w16 (load_list a len m) i = load16 (a + BitVec.ofNat 64 (2 * i)) m := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [getLsbD_w16 _ _ hz, nth_load_list a m (by omega), ← Arm.add_ofNat_add_ofNat]
  exact (getLsbD_load (n := 16) (k := 2) _ m hz hz).symm

/-- A word of eight bytes of the list is a load of eight bytes. -/
theorem le64_at_load_list (a : BitVec 64) (m : Memory) {len i : Nat} (hi : i + 8 ≤ len) :
    le64_at (load_list a len m) i = load64 (a + BitVec.ofNat 64 i) m := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [getLsbD_le64_at _ _ hz, nth_load_list a m (by omega), ← Arm.add_ofNat_add_ofNat]
  exact (getLsbD_load (n := 64) (k := 8) _ m hz hz).symm

/-- A bit of the block of sixteen bytes of a list. -/
theorem getLsbD_block_of (b : List (BitVec 8)) {z : Nat} (hz : z < 128) :
    (block_of b).getLsbD z = (nth (z / 8) b).getLsbD (z % 8) := by
  have hc : ∀ q, q < 16 → ∀ r, r < 8 → (block_of b).getLsbD (8 * q + r) = (nth q b).getLsbD r := by
    have h : ∀ z, (block_of b).getLsbD z = _ := fun z => BitVec.getLsbD_append (x := nth 15 b)
    simp only [BitVec.getLsbD_append] at h
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, h,
      Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT,
      Nat.reduceSub, ite_true, ite_false, and_self]
  have hsum : 8 * (z / 8) + z % 8 = z := by omega
  rw [← hc (z / 8) (by omega) (z % 8) (by omega), hsum]

/-- A block of sixteen bytes of the list is a load of sixteen bytes. -/
theorem block_of_load_list (a : BitVec 64) (m : Memory) {len i : Nat} (hi : i + 16 ≤ len) :
    block_of ((load_list a len m).drop i) = load128 (a + BitVec.ofNat 64 i) m := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [getLsbD_block_of _ hz, nth_drop, nth_load_list a m (by omega), ← Arm.add_ofNat_add_ofNat]
  exact (getLsbD_load (n := 128) (k := 16) _ m hz hz).symm

/-- Lane `l` of 16 bits of a load of `K` bytes at entry `i` of an array is entry `i + l`. -/
theorem lane16_load {N K : Nat} (a : BitVec 64) (m : Memory) {len i l : Nat} (hN : N = 8 * K)
    (hl : 2 * l + 2 ≤ K) (hi : 2 * (i + l) + 2 ≤ len) :
    (load N K (a + BitVec.ofNat 64 (2 * i)) m).extractLsb' (16 * l) 16 =
      w16 (load_list a len m) (i + l) := by
  have h16 : 16 * l = 8 * (2 * l) := by omega
  rw [h16, extract_load (k := 2) _ m (2 * l) hN rfl hl, w16_load_list a m hi,
    Arm.add_ofNat_add_ofNat, ← Nat.mul_add]
  rfl

/-- `squeezed` in a memory, from the lanes that were stored. -/
theorem squeezed_of_memory {s : List (BitVec 64)} {out : BitVec 64} {m : Memory} {rw nb : Nat}
    (h : ∀ k l, k < nb → l < rw →
      load64 (out + BitVec.ofNat 64 (8 * (rw * k + l))) m = nth l (iter_p s (k + 1))) :
    load_list out (8 * rw * nb) m = squeezed s (8 * rw) (8 * rw * nb) := by
  refine squeezed_of_lanes (length_load_list _ _ _) fun k l hk hl => ?_
  have hmul : rw * (k + 1) ≤ rw * nb := Nat.mul_le_mul_left rw hk
  rw [Nat.mul_succ] at hmul
  rw [le64_at_load_list out m (by rw [Nat.mul_assoc]; omega), h k l hk hl]

/-- `absorb_blocks` of an array in a memory, over the loads of its words. -/
theorem absorb_blocks_memory {rw nb : Nat} (hrw : 0 < rw) (s : List (BitVec 64)) (a : BitVec 64)
    (m : Memory) :
    absorb_blocks s (load_list a (8 * rw * nb) m) (8 * rw) =
      absorb_words rw s (fun t => load64 (a + BitVec.ofNat 64 (8 * t)) m) nb := by
  rw [absorb_blocks_eq_words hrw s (length_load_list _ _ _)]
  exact absorb_words_congr fun t ht =>
    le64_at_load_list a m (by rw [Nat.mul_assoc]; omega)

end FrodoAsm.Frodo
