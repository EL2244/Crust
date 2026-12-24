import Proof.Common.MemFrame

/-!
# The words that a memory has from an address, as a list

`memory_words a k mem` is the list of the `k` words of eight bytes that a memory has from `a`,
the first at `a`. At a count that is a numeral,
`simp only [memory_words_cons, memory_words_zero, BitVec.add_assoc, BitVec.reduceAdd]`
writes the list out as the reads at `a`, `a + 8#64`, `a + 16#64` and so on: the last two
names of the set add the numerals of each address.
-/

namespace FrodoAsm

/-- `memory_words a k mem` has `k` words. -/
theorem memory_words_length (a : BitVec 64) (k : Nat) (mem : Memory) :
    (memory_words a k mem).length = k := by
  rw [memory_words, List.length_map, List.length_range]

/-- The list of `k + 1` words from `a` is the list of the first `k` and then the word at
`a + 8 * k`. -/
theorem memory_words_succ (a : BitVec 64) (k : Nat) (mem : Memory) :
    memory_words a (k + 1) mem =
      memory_words a k mem ++ [load64 (a + BitVec.ofNat 64 (8 * k)) mem] := by
  simp only [memory_words_def, List.range_succ, List.map_append, List.map_cons, List.map_nil]

/-- The list of no words is empty. -/
theorem memory_words_zero (a : BitVec 64) (mem : Memory) : memory_words a 0 mem = [] := rfl

/-- The list of `k + 1` words from `a` is the word at `a` and then the list of the `k` words
from `a + 8`. -/
theorem memory_words_cons (a : BitVec 64) (k : Nat) (mem : Memory) :
    memory_words a (k + 1) mem = load64 a mem :: memory_words (a + 8#64) k mem := by
  induction k with
  -- One word: it is at `a + 8 * 0`, which is `a`.
  | zero =>
    have h0 : a + BitVec.ofNat 64 (8 * 0) = a := BitVec.add_zero a
    rw [memory_words_succ, h0, memory_words_zero, memory_words_zero, List.nil_append]
  -- A word more: it is last in both lists, at `a + 8 * (k + 1)`, which is `a + 8 + 8 * k`.
  | succ k ih =>
    have hk : 8 * (k + 1) = 8 + 8 * k := by omega
    have ha : a + BitVec.ofNat 64 (8 * (k + 1)) = a + 8#64 + BitVec.ofNat 64 (8 * k) := by
      rw [hk, BitVec.ofNat_add, BitVec.add_assoc]
    rw [memory_words_succ a (k + 1), ih, memory_words_succ (a + 8#64) k, ha, List.cons_append]

/-- The `n` words at an address are the same in two memories that agree outside the regions `rs`,
where the `8 * n` bytes of the words do not overlap a region of `rs`:
`load64_of_agrees_outside` of `Proof/Common/MemFrame.lean` at each word. So words of a frame
are kept by a segment that stores inside several parts of the frame, each outside them. -/
theorem memory_words_of_agrees_outside {rs : List (BitVec 64 × Nat)} {mem mem' : Memory}
    (hag : agrees_outside rs mem mem') (a : BitVec 64) (n : Nat)
    (hno : ∀ r : BitVec 64 × Nat, r ∈ rs → no_overlap (a, 8 * n) r) :
    memory_words a n mem' = memory_words a n mem := by
  rw [memory_words_def, memory_words_def]
  refine List.map_congr_left fun (i : Nat) (hi : i ∈ List.range n) => ?_
  have hin : i < n := List.mem_range.mp hi
  -- Word `i` is the eight bytes at offset `8 * i`, which are among the `8 * n`.
  exact load64_of_agrees_outside hag (a + BitVec.ofNat 64 (8 * i))
    fun (r : BitVec 64 × Nat) (hr : r ∈ rs) =>
      no_overlap_offset (hno r hr) (8 * i) 8 (by omega : 8 * i + 8 ≤ 8 * n)

end FrodoAsm
