import Proof.Frodo.Aes
import Proof.Frodo.Mem
import Proof.Frodo.Products
import Proof.Common.MemoryWords

/-!
# Clauses of the contracts as loads

Parts of arrays, states of Keccak, stored rows and the table of the aarch64 products, each as the
words that a memory has.
-/

namespace FrodoAsm.Frodo

open Keccak

/-! ## Parts of arrays -/

theorem length_subrange {α : Type} {l : List α} {i k : Nat} (h : i + k ≤ l.length) :
    (subrange l i (i + k)).length = k := by
  rw [subrange, List.length_drop, List.length_take]
  omega

theorem nth_subrange {α : Type} [OfNat α 0] (l : List α) {i k t : Nat} (ht : t < k) :
    nth t (subrange l i (i + k)) = nth (i + t) l := by
  rw [subrange, nth_drop, nth_take _ (by omega)]

/-- A part of an array of bytes is the array at that offset. -/
theorem subrange_load_list (a : BitVec 64) (m : Memory) {len i k : Nat} (h : i + k ≤ len) :
    subrange (load_list a len m) i (i + k) = load_list (a + BitVec.ofNat 64 i) k m := by
  have hl : (subrange (load_list a len m) i (i + k)).length = k :=
    length_subrange (by rwa [length_load_list])
  refine ext_nth (by rw [hl, length_load_list]) fun t ht => ?_
  rw [hl] at ht
  rw [nth_subrange _ ht, nth_load_list a m (by omega), nth_load_list _ m ht,
    Arm.add_ofNat_add_ofNat]

/-- An entry of stored rows is a load of two bytes. -/
theorem stored16_read (a : BitVec 64) (m : Memory) {len stride r j : Nat}
    (h : r * stride + 2 * j + 2 ≤ len) :
    stored16 (load_list a len m) stride r j =
      load16 (a + BitVec.ofNat 64 (r * stride + 2 * j)) m := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [stored16, getLsbD_w16 _ _ hz, nth_drop, nth_load_list a m (by omega), ← Nat.add_assoc,
    ← Arm.add_ofNat_add_ofNat]
  exact (getLsbD_load (n := 16) (k := 2) _ m hz hz).symm

/-! ## States -/

theorem nth_memory_words (a : BitVec 64) (m : Memory) {k i : Nat} (hi : i < k) :
    nth i (memory_words a k m) = load64 (a + BitVec.ofNat 64 (8 * i)) m :=
  memory_words_def a k m ▸ nth_map_range _ hi

/-- A state in a memory is the lanes of its loads. -/
theorem memory_words_eq_lanes (a : BitVec 64) (m : Memory) :
    memory_words a 25 m = lanes fun l => load64 (a + BitVec.ofNat 64 (8 * l)) m :=
  memory_words_def a 25 m

/-- The state at the start of an array of bytes. -/
theorem lanes_of_load_list (a : BitVec 64) (m : Memory) {len : Nat} (h : 200 ≤ len) :
    lanes_of (load_list a len m) = memory_words a 25 m :=
  (lanes_congr fun l hl => le64_at_load_list a m (by omega)).trans
    (memory_words_eq_lanes a m).symm

/-- State `u` of an array of states in a memory. -/
theorem group_memory_words (a : BitVec 64) (m : Memory) {k u : Nat} (h : 25 * u + 25 ≤ k) :
    group (memory_words a k m) u = memory_words (a + BitVec.ofNat 64 (200 * u)) 25 m := by
  have hl : (group (memory_words a k m) u).length = 25 :=
    length_subrange (by rwa [memory_words_length])
  refine ext_nth (by rw [hl, memory_words_length]) fun t ht => ?_
  rw [hl] at ht
  have hoff : 8 * (25 * u + t) = 200 * u + 8 * t := by omega
  rw [group, nth_subrange _ ht, nth_memory_words a m (by omega), nth_memory_words _ m ht,
    Arm.add_ofNat_add_ofNat, hoff]

/-- `permuted` of `p` states in two memories. -/
theorem permuted_of_memory {a : BitVec 64} {m m' : Memory} {p : Nat}
    (h : ∀ u, u < p → memory_words (a + BitVec.ofNat 64 (200 * u)) 25 m' =
      keccak_f (memory_words (a + BitVec.ofNat 64 (200 * u)) 25 m)) :
    permuted (memory_words a (25 * p) m) (memory_words a (25 * p) m') := by
  refine ⟨by rw [memory_words_length, memory_words_length], fun u hu => ?_⟩
  rw [memory_words_length] at hu
  rw [group_memory_words a m (by omega), group_memory_words a m' (by omega), h u (by omega)]

/-! ## The table of the aarch64 products -/

theorem holds_operand_mla {table s : List (BitVec 8)} {n : Nat} :
    holds_operand .Mla table s n ↔
      ∀ k i, k < 8 → i < n → w16 table (16 * i + 8 + k) = w16 s (k * n + i) := by
  simp only [holds_operand, word_eq_word_iff]

/-- A byte is an entry modulo 256 where it is the low byte of its word, and only there. -/
theorem byte_eq_word_emod_iff {b : BitVec 8} {m : List (BitVec 8)} {i : Nat} :
    (b.toNat : Int) = word m i % 256 ↔ b = lo8 (w16 m i) := by
  have h := (nth (2 * i) m).isLt
  rw [lo8_w16, word, ← BitVec.toNat_inj]
  omega

theorem holds_operand_dot {table s : List (BitVec 8)} {n : Nat} :
    holds_operand .Dot table s n ↔
      (∀ k i, k < 8 → i < n →
        nth (128 * (i / 4) + 64 + 4 * k + i % 4) table = lo8 (w16 s (k * n + i))) ∧
      ∀ k, k < 8 → w16 table (16 * n + 120 + k) = 128#16 * bsum n fun i => w16 s (k * n + i) := by
  simp only [holds_operand, byte_eq_word_emod_iff, word_eq_emod_iff, BitVec.ofInt_mul, ofInt_sum,
    ofInt_word]
  rfl

/-- `two_rounds` in the instructions of aarch64. -/
theorem two_rounds_eq (rk : List (BitVec 8)) (i j : Nat) :
    two_rounds128 rk (aes_input i j) = aes_pre (rkey rk) (inblock i j) := by
  rw [two_rounds128, CIPHER_rounds_eq rk _ (by decide), aes_pre, aesmc_aese, aesmc_aese]
  rfl

/-- The term of index `i` as a block, for the round keys `k` and the step 1 or 65536. -/
def term128 (k : Nat → BitVec 128) (by_column : Bool) (i : Nat) : BitVec 128 :=
  aes_pre k (BitVec.ofNat 128 (if by_column then 65536 * i else i)) ^^^ aes_pre k 0#128

/-- The term of an index is the bytes of that block. -/
theorem index_term_eq (rk : List (BitVec 8)) (by_column : Bool) {i : Nat} (hi : i < 65536) :
    index_term rk by_column i =
      (List.range 16).map (Fips197.byte (term128 (rkey rk) by_column i)) := by
  have h0 : 0 < 65536 := by decide
  cases by_column <;>
    simp only [index_term_words, term128, Bool.false_eq_true, ite_true, ite_false, two_rounds_eq,
      inblock_eq hi h0, inblock_eq h0 hi, inblock_eq h0 h0, Nat.mul_zero, Nat.add_zero,
      Nat.zero_add, Fips197.ADDROUNDKEY]

/-- Sixteen bytes of a memory are the bytes of a block where their load is the block, and only
there. -/
theorem load_list_eq_bytes_iff (a : BitVec 64) (m : Memory) (x : BitVec 128) :
    load_list a 16 m = (List.range 16).map (Fips197.byte x) ↔ load128 a m = x := by
  have hb : ∀ i, i < 16 → Fips197.byte (load128 a m) i = m (a + BitVec.ofNat 64 i) := by
    intro i hi
    have h := block_of_load_list a m (len := 16) (i := 0) (Nat.le_refl 16)
    rw [List.drop_zero, BitVec.add_zero] at h
    rw [← h, block_of, byte_block _ hi, nth_load_list a m hi]
  rw [load_list_range, List.map_inj_left]
  refine ⟨fun h => block_ext fun i hi => ?_, fun h i hi => ?_⟩
  · rw [hb i hi, h i (List.mem_range.mpr hi)]
  · rw [← h, hb i (List.mem_range.mp hi)]

/-- The terms of a table in a memory, as loads of sixteen bytes. -/
theorem holds_terms_read {layout : Layout} (a : BitVec 64) (m : Memory) (rk : List (BitVec 8))
    (by_column : Bool) {n : Nat} (hn : n ≤ 65536) :
    holds_terms layout (load_list a (32 * n + 256) m) rk by_column n ↔
      ∀ i, i < n → load128 (a + BitVec.ofNat 64 (term_at layout i)) m =
        term128 (rkey rk) by_column i := by
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hat : term_at layout i + 16 ≤ 32 * n + 256 := by
    cases layout <;> simp only [term_at] <;> omega
  rw [subrange_load_list a m hat, index_term_eq rk by_column (by omega),
    load_list_eq_bytes_iff]

end FrodoAsm.Frodo
