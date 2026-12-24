import Aggregate.Outer.Statement.Entries
import Refine.Aggregate.Proof.Check.MathList

open Finset Aggregate.Iop.Entries

namespace Refine.Aggregate.Math.Check

def keep (n lo : ℕ) : ℕ := if lo + 8 ≤ n then 255 else 2 ^ (n - lo) - 1

theorem keep_lt (n lo : ℕ) : keep n lo < 256 := by
  unfold keep
  split_ifs with h
  · norm_num
  · have : 2 ^ (n - lo) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem keep_iff (n lo x : ℕ) :
    x &&& (255 - keep n lo) = 0 ↔ ∀ z < 8, x.testBit z = true → lo + z < n := by
  have := and_not_eq_zero (w := 8) (x := x) (keep_lt n lo)
  rw [show 2 ^ 8 - 1 = 255 by norm_num] at this
  rw [this]
  refine forall₂_congr fun z hz => imp_congr_right fun _ => ?_
  unfold keep
  split_ifs with h
  · rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega
  · rw [Nat.testBit_two_pow_sub_one]; simp; omega

def Kept (map : List ℕ) (n m : ℕ) : Prop :=
  ∀ i < m, map.getD i 0 &&& (255 - keep n (8 * i)) = 0

theorem kept_succ (map : List ℕ) (n m : ℕ) :
    Kept map n (m + 1) ↔ Kept map n m ∧ map.getD m 0 &&& (255 - keep n (8 * m)) = 0 :=
  Nat.forall_lt_succ_right

theorem kept_iff (map : List ℕ) (n : ℕ) :
    Kept map n map.length ↔ ∀ o ∈ bitSet 8 map, o < n := by
  constructor
  · intro h o ho
    have hl := lt_of_mem_bitSet ho
    rw [mem_bitSet (by norm_num)] at ho
    have := (keep_iff _ _ _).1 (h (o / 8) (by omega)) (o % 8) (by omega) ho
    omega
  · intro h i _
    exact (keep_iff _ _ _).2 fun z hz hb => h _ ((mem_bitSet_add map i hz).2 hb)

def mapWords (map : List ℕ) (words m : ℕ) : List ℕ :=
  (List.range m).foldl (fun ws i => orByte ws i (map.getD i 0)) (List.replicate words 0)

theorem mapWords_zero (map : List ℕ) (words : ℕ) :
    mapWords map words 0 = List.replicate words 0 := rfl

theorem mapWords_succ (map : List ℕ) (words m : ℕ) :
    mapWords map words (m + 1) = orByte (mapWords map words m) m (map.getD m 0) := by
  simp [mapWords, List.range_succ]

@[simp] theorem length_mapWords (map : List ℕ) (words m : ℕ) :
    (mapWords map words m).length = words := by
  induction m with
  | zero => simp [mapWords_zero]
  | succ m ih => simp [mapWords_succ, ih]

theorem mem_mapWords {map : List ℕ} (h : Below 8 map) (words m p : ℕ) :
    p ∈ bitSet 64 (mapWords map words m) ↔ p < 64 * words ∧ p < 8 * m ∧ p ∈ bitSet 8 map := by
  induction m with
  | zero => simp [mapWords_zero]
  | succ m ih =>
    rw [mapWords_succ, mem_orByte _ _ (h.getD m), ih, length_mapWords,
      mem_bitSet (w := 8) (by norm_num)]
    constructor
    · rintro (⟨a, b, c⟩ | ⟨a, rfl, c⟩)
      · exact ⟨a, by omega, c⟩
      · exact ⟨a, by omega, c⟩
    · rintro ⟨a, b, c⟩
      by_cases hp : p / 8 = m
      · exact Or.inr ⟨a, hp, hp ▸ c⟩
      · exact Or.inl ⟨a, by omega, c⟩

theorem bitSet_mapWords {map : List ℕ} (h : Below 8 map) {n words : ℕ} (hn : n ≤ 64 * words)
    (hk : Kept map n map.length) : bitSet 64 (mapWords map words map.length) = bitSet 8 map := by
  ext p
  rw [mem_mapWords h]
  exact ⟨fun a => a.2.2, fun a =>
    ⟨lt_of_lt_of_le ((kept_iff _ _).1 hk p a) hn, lt_of_mem_bitSet a, a⟩⟩

theorem count_mapWords {map : List ℕ} (h : Below 8 map) {n words : ℕ} (hn : n ≤ 64 * words)
    (hk : Kept map n map.length) :
    popTo 64 (mapWords map words map.length) words = #(bitSet 8 map) := by
  rw [← bitSet_mapWords h hn hk, card_bitSet (by norm_num), length_mapWords]

def entryFrom (first : ℕ) (map : List ℕ) : Entry := ⟨first % 16, first / 16, bitSet 8 map⟩

theorem and_fifteen (x : ℕ) : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4

theorem shift_four (x : ℕ) : x >>> 4 = x / 16 := Nat.shiftRight_eq_div_pow x 4

def copyTo (bits u : List ℕ) (at' m : ℕ) : List ℕ :=
  (List.range m).foldl (fun u i => orByte u (at' + i) (byteOf bits i)) u

theorem copyTo_zero (bits u : List ℕ) (a : ℕ) : copyTo bits u a 0 = u := rfl

theorem copyTo_succ (bits u : List ℕ) (a m : ℕ) :
    copyTo bits u a (m + 1) = orByte (copyTo bits u a m) (a + m) (byteOf bits m) := by
  simp [copyTo, List.range_succ]

@[simp] theorem length_copyTo (bits u : List ℕ) (a m : ℕ) :
    (copyTo bits u a m).length = u.length := by
  induction m with
  | zero => rfl
  | succ m ih => simp [copyTo_succ, ih]

theorem mem_copyTo (bits u : List ℕ) (a m p : ℕ) :
    p ∈ bitSet 64 (copyTo bits u a m) ↔ p ∈ bitSet 64 u ∨
      (p < 64 * u.length ∧ ∃ o < 8 * m, o ∈ bitSet 64 bits ∧ p = 8 * a + o) := by
  induction m with
  | zero => simp [copyTo_zero]
  | succ m ih =>
    rw [copyTo_succ, mem_orByte _ _ (byteOf_lt _ _), ih, length_copyTo,
      testBit_byteOf _ _ (Nat.mod_lt _ (by norm_num)), or_assoc]
    apply or_congr_right
    constructor
    · rintro (⟨h, o, a1, a2, a3⟩ | ⟨h, a1, a2⟩)
      · exact ⟨h, o, by omega, a2, a3⟩
      · exact ⟨h, _, by omega, a2, by omega⟩
    · rintro ⟨h, o, a1, a2, a3⟩
      by_cases ho : o < 8 * m
      · exact Or.inl ⟨h, o, ho, a2, a3⟩
      · exact Or.inr ⟨h, by omega, by rwa [show 8 * m + p % 8 = o by omega]⟩

end Refine.Aggregate.Math.Check
