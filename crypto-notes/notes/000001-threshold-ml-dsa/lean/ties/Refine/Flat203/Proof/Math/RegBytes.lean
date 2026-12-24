import Refine.Flat.Statement.Object
import Refine.Aggregate.Proof.Check.MathOpen
/-! # Fields in words, the words of a bitmap and the words of a message -/
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.MessageClaim Refine.Flat Refine.Aggregate.Codes Refine.Aggregate.Math.Check
open Common (Bytes)
open Aggregate.Reader (wordsOf)

/-- A field of at most 64 bits lies in two words. -/
theorem field_two (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ 64) (s n : ℕ) (hn : n ≤ 64) :
    Nat.ofDigits (2 ^ 64) l / 2 ^ s % 2 ^ n = (l.getD (s / 64) 0 + l.getD (s / 64 + 1) 0 * 2 ^ 64) / 2 ^ (s % 64) % 2 ^ n := by
  have e : 2 ^ s = (2 ^ 64) ^ (s / 64) * 2 ^ (s % 64) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e, ← Nat.div_div_eq_div_mul, Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by positivity) _ hl]
  have g (k : ℕ) : l.getD (s / 64 + k) 0 = (l.drop (s / 64)).getD k 0 := by simp [List.getD_eq_getElem?_getD]
  rw [← Nat.add_zero (s / 64), g, Nat.add_zero, g]
  have hr : s % 64 < 64 := Nat.mod_lt _ (by norm_num)
  generalize s % 64 = r at hr
  rcases l.drop (s / 64) with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · simp
  · have : (2 : ℕ) ^ 64 * (2 ^ 64 * Nat.ofDigits (2 ^ 64) t) = 2 ^ r * (2 ^ n * (2 ^ (128 - r - n) * Nat.ofDigits (2 ^ 64) t)) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add]
      congr 2
      omega
    rw [Nat.ofDigits_cons, Nat.ofDigits_cons, mul_add, ← add_assoc, this, Nat.add_mul_div_left _ _ (by positivity),
      Nat.add_mul_mod_self_left]
    simp [mul_comm]

theorem wordsOf_take (k : ℕ) (b : Bytes) (h : 8 * k ≤ b.length) : wordsOf (b.take (8 * k)) = (wordsOf b).take k := by
  have l1 : (wordsOf (b.take (8 * k))).length = k := by rw [length_wordsOf, List.length_take]; omega
  have l2 := length_wordsOf b
  refine List.ext_getElem (by rw [l1, List.length_take]; omega) fun i h1 h2 => ?_
  rw [List.getElem_take, ← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 (by omega)]
  refine Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)
  rw [testBit_wordsOf, testBit_wordsOf]
  by_cases c : j < 64
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega)]
  · simp [c]

theorem sum_bits (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : (∑ b ∈ range n, if p b then 2 ^ b else 0) < 2 ^ n ∧
    ∀ j, (∑ b ∈ range n, if p b then 2 ^ b else 0).testBit j = decide (j < n ∧ p j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    refine ⟨by split_ifs <;> omega, fun j => ?_⟩
    split_ifs with c
    · rw [add_comm, ← Nat.mul_one (2 ^ n), Nat.testBit_two_pow_mul_add _ ih.1, ih.2]
      split_ifs with d
      · simp [d, Nat.lt_succ_of_lt d]
      · by_cases f : j = n
        · simp [f, c]
        · rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]
          simp; omega
    · rw [add_zero, ih.2, decide_eq_decide]
      exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨lt_of_le_of_ne (by omega) fun f => c (f ▸ h.2), h.2⟩⟩

/-- The words of the bitmap are those that the model writes from the set indices. -/
theorem map_words {nk : ℕ} {o : Bytes} (h : Laid nk o) : wordsOf (o.take (8 * mapWords nk)) =
    (List.range ((nk + 63) / 64)).map fun a =>
      (.ofNat _ (∑ b ∈ range 64, if 64 * a + b ∈ signersOf nk o then 2 ^ b else 0) : Word) := by
  obtain ⟨h8, hl, hz⟩ := h
  have l2 := length_wordsOf o
  rw [wordsOf_take _ _ hl]
  unfold mapWords at *
  refine List.ext_getElem (by simp; omega) fun a h1 h2 => ?_
  have ha : a < (nk + 63) / 64 := by simpa using h2
  rw [List.getElem_take, List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 (by omega)]
  obtain ⟨b1, b2⟩ := sum_bits (fun b => 64 * a + b ∈ signersOf nk o) 64
  refine Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt b1, b2]
  by_cases c : j < 64
  · have e : IsSet o (64 * a + j) ↔ ((wordsOf o).getD a 0).val.testBit j = true := by
      rw [IsSet, show (64 * a + j) / 64 = a by omega, show (64 * a + j) % 64 = j by omega]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, signersOf, mem_filter, mem_range, ← e]
    exact ⟨fun x => ⟨c, by_contra fun y => hz _ (by omega) (by omega) x, x⟩, fun x => x.2.2⟩
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Fin.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [c]

/-- Bytes with the bits of the padded message give its first 26 words. -/
theorem padded_words (m b : Bytes) (hm : m.length ≤ 207) (hb : ∀ p, (b.getD p 0).val = (m.getD p 0).val ^^^
    (if p = m.length then 31 else 0) ^^^ if p = (if m.length ≤ 71 then 71 else 207) then 128 else 0) {i : ℕ} (hi : i < 26) :
    (wordsOf b).getD i 0 = (sw m i).toFin := by
  refine Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)
  rw [testBit_wordsOf, sw_low m i hi]
  refine .trans ?_ (bodyW_bit _ i j).symm
  rw [msgPad_bit m hm _ _ (Nat.mod_lt _ (by norm_num)), hb, Nat.testBit_xor, Nat.testBit_xor, Bool.xor_assoc]
  generalize (if m.length ≤ 71 then 71 else 207) = q
  congr 3
  · split_ifs with c
    · rw [bit_1f]; simp [c]
    · simp [c]
  · split_ifs with c
    · rw [bit_80, decide_eq_decide]; omega
    · simp [c]

end Refine.Flat203
