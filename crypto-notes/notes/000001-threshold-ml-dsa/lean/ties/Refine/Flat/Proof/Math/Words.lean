import Refine.Flat.Statement.Object
import Refine.Aggregate.Proof.Check.MathOpen
/-! # Bytes read as words, and the bits of a bitmap -/
namespace Refine.Flat
open Finset Aggregate.Iop Aggregate.Reader Refine.Aggregate
open Aggregate.Iop.MessageClaim (chunks8 leWord)
open Common (Bytes)

theorem words_nil : wordsOf [] = [] := by rw [wordsOf, chunks8]; rfl
theorem words_cons {b : Bytes} (h : b ≠ []) : wordsOf b = (leWord (b.take 8)).toFin :: wordsOf (b.drop 8) := by
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [wordsOf, chunks8]; rfl
theorem words_drop : ∀ (k : ℕ) (b : Bytes), wordsOf (b.drop (8 * k)) = (wordsOf b).drop k
  | 0, _ => rfl
  | k + 1, b => by
    by_cases h : b = []
    · subst h; simp [words_nil]
    · rw [words_cons h, List.drop_succ_cons, ← words_drop k, List.drop_drop, show 8 + 8 * k = 8 * (k + 1) by ring]
theorem words_take : ∀ (k : ℕ) (b : Bytes), wordsOf (b.take (8 * k)) = (wordsOf b).take k
  | 0, _ => by simp [words_nil]
  | k + 1, b => by
    by_cases h : b = []
    · subst h; simp [words_nil]
    · rw [words_cons h, List.take_succ_cons, ← words_take k, words_cons (b := b.take (8 * (k + 1))) (by simpa using h),
        List.take_take, List.drop_take, show min 8 (8 * (k + 1)) = 8 by omega, show 8 * (k + 1) - 8 = 8 * k by omega]
theorem length_words (b : Bytes) : (wordsOf b).length = (b.length + 7) / 8 := Math.Check.length_wordsOf b
theorem isSet_iff (o : Bytes) (i : ℕ) : IsSet o i ↔ (o.getD (i / 8) 0).val.testBit (i % 8) := by
  rw [IsSet, Math.Check.testBit_wordsOf, show 8 * (i / 64) + i % 64 / 8 = i / 8 by omega, show i % 64 % 8 = i % 8 by omega]
  simp [Nat.mod_lt i (show 0 < 64 by norm_num)]

theorem sum_bits : ∀ (n x : ℕ), x < 2 ^ n → ∑ b ∈ range n, (if x.testBit b then 2 ^ b else 0) = x
  | 0, x, h => by simp at h; simp [h]
  | n + 1, x, h => by
    have ih := sum_bits n (x / 2) (by rw [pow_succ] at h; omega)
    rw [sum_range_succ']
    simp only [Nat.testBit_succ, pow_succ, Nat.testBit_zero, pow_zero]
    rw [show (∑ b ∈ range n, if (x / 2).testBit b then 2 ^ b * 2 else 0) = (∑ b ∈ range n, if (x / 2).testBit b then 2 ^ b else 0) * 2 by
      rw [sum_mul]; exact sum_congr rfl fun b _ => by split <;> simp, ih]
    by_cases e : x % 2 = 1 <;> simp [e] <;> omega
/-- The words of the bitmap are those that the model writes from the set indices. -/
theorem bitmap_words {nk : ℕ} {o : Bytes} (h : Laid nk o) : wordsOf (o.take (8 * mapWords nk)) =
    (List.range ((nk + 63) / 64)).map fun a =>
      (.ofNat _ (∑ b ∈ range 64, if 64 * a + b ∈ signersOf nk o then 2 ^ b else 0) : Word) := by
  obtain ⟨-, h2, h3⟩ := h
  have hl : mapWords nk ≤ (wordsOf o).length := by rw [length_words]; omega
  rw [words_take]
  refine List.ext_getElem (by simp [mapWords] at hl ⊢; omega) fun a h4 h5 => ?_
  have ha : a < mapWords nk := by simpa [mapWords] using h5
  rw [List.getElem_take, List.getElem_map, List.getElem_range]
  have : ∑ b ∈ range 64, (if 64 * a + b ∈ signersOf nk o then 2 ^ b else 0) = ((wordsOf o).getD a 0).val := by
    rw [← sum_bits 64 _ ((wordsOf o).getD a 0).isLt]
    refine sum_congr rfl fun b hb => if_congr ?_ rfl rfl
    have hb := mem_range.1 hb
    have e : IsSet o (64 * a + b) ↔ ((wordsOf o).getD a 0).val.testBit b := by
      rw [IsSet, show (64 * a + b) / 64 = a by omega, show (64 * a + b) % 64 = b by omega]
    rw [← e]
    simp only [signersOf, mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by_contra fun c => h3 _ (by omega) (by omega) h, h⟩⟩
  rw [this, List.getD_eq_getElem _ _ (by omega)]
  exact (Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))).symm
open Classical in
/-- The set indices, rising. -/
theorem sort_signers (nk : ℕ) (o : Bytes) : (signersOf nk o).sort (· ≤ ·) = (List.range nk).filter fun i => IsSet o i := by
  refine List.Perm.eq_of_pairwise' (pairwise_sort _ _) ((List.pairwise_le_range).filter _) ?_
  refine (List.perm_ext_iff_of_nodup (sort_nodup _ _) (List.nodup_range.filter _)).2 fun i => ?_
  simp [signersOf]

end Refine.Flat
