import Common.Tools.Encoding
import Rime.Mldsa87.Proof.HashBytes.OffsetTurn
import Rime.Mldsa87.Proof.HashBytes.Reset
open Common.Digits Rime.Mldsa87.Encoding
noncomputable section
namespace Rime.Mldsa87.Streamed
open Finset Function Shared.Games Common
theorem fits_iff {e v : ℕ} : fits e v = true ↔ e < 80 ∧ v % 2048 ≤ 1712 + e := by simp [fits]
theorem drop_step {n : ℕ} (h : n < 80) (l : List ℕ) : ∃ l' : List ℕ,
    ((l.map (· % 2048)).dropWhile (1712 + n < ·)).tail = l'.map (· % 2048) ∧
    ((l.map (· % 2048)).dropWhile (1712 + n < ·)).headD (1712 + n) = (taken fits n l).headD (1712 + n) % 2048 ∧
    taken fits (n + 1) l' = (taken fits n l).tail := by
  induction l with
  | nil => exact ⟨[], rfl, by simp [taken]; omega, rfl⟩
  | cons v l ih =>
    by_cases c : v % 2048 ≤ 1712 + n
    · exact ⟨l, by simp [c.not_gt], by simp [c.not_gt, taken, fits_iff, h, c],
        by simp [taken, fits_iff, h, c]⟩
    · simpa [List.dropWhile_cons, not_le.1 c, taken, fits_iff, c] using ih
def picked (s : ℕ) (ws : List ℕ) (e : ℕ) : ℕ × Bool := ((taken fits 0 ws).getD e (1712 + e) % 2048, s.testBit e)
theorem fold_state (s : ℕ) (ws : List ℕ) {n : ℕ} (h : n ≤ 80) : ∃ l : List ℕ,
    (List.range n).foldl (place s) (ws.map (· % 2048), fun _ => 0) = (l.map (· % 2048), state (picked s ws) n) ∧
    taken fits n l = (taken fits 0 ws).drop n := by
  induction n with
  | zero => exact ⟨ws, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨l, a, b⟩ := ih (by omega)
    obtain ⟨l', c, d, e⟩ := drop_step (n := n) (by omega) l
    refine ⟨l', ?_, by rw [e, b, List.tail_drop]⟩
    rw [List.range_succ, List.foldl_append, a]
    simp only [List.foldl_cons, List.foldl_nil, place, c, d, b, state, forth, picked, List.headD_eq_head?_getD, List.head?_drop,
      List.getD_eq_getElem?_getD]
theorem picked_ranged (s : ℕ) (ws : List ℕ) : Ranged (picked s ws) 80 := fun e he => by
  simp only [picked]
  by_cases c : e < (taken fits 0 ws).length
  · have := fits_iff.1 (taken_ok 0 ws e c)
    rw [List.getD_eq_getElem _ _ c]; omega
  · rw [List.getD_eq_default _ _ (not_lt.1 c)]; omega
theorem spread_state (x : B 816) : spread x = fun p => state (picked (le (B.take 10 x)) (words x)) 80 p.val := by
  obtain ⟨l, a, -⟩ := fold_state (le (B.take 10 x)) (words x) le_rfl
  simp only [spread, a]
theorem card_marked {n m : ℕ} (h : n = m) (y : ℕ → SignType) : #{p : Fin n | y p ≠ 0} = (marked m y).length := by
  subst h
  rw [marked_card, ← card_map Fin.valEmbedding]
  congr 1; ext p
  simp only [mem_map, mem_filter, mem_univ, true_and, mem_range, Fin.valEmbedding_apply]
  exact ⟨fun ⟨a, b, c⟩ => c ▸ ⟨a.2, b⟩, fun ⟨a, b⟩ => ⟨⟨p, a⟩, b, rfl⟩⟩
theorem spread_weight (x : B 816) : #{p | spread x p ≠ 0} = 80 := by
  rw [spread_state]; exact (card_marked (by norm_num) _).trans (state_facts (picked_ranged _ _)).2
theorem offsetOf_val (x : B 816) : (offsetOf x).1 = spread x := by rw [offsetOf, dif_pos (spread_weight x)]

theorem slice_val {n : ℕ} (a m : ℕ) (x : B n) (i : Fin m) : B.slice a m x i = x.bytes.getD (a + i) 0 := by
  unfold B.slice; split_ifs with h
  · simp [B.bytes, h]
  · rw [List.getD_eq_default _ _ (by rw [bytes_len]; omega)]
theorem word_val (x : B 816) (i : ℕ) : le (B.slice (10 + 2 * i) 2 x) =
    (x.bytes.getD (10 + 2 * i) 0).val + (x.bytes.getD (10 + 2 * i + 1) 0).val * 256 := by
  simp [le, Fin.sum_univ_two, slice_val]
theorem words_length (x : B 816) : (words x).length = 403 := by simp [words]
theorem words_lt (x : B 816) : ∀ v ∈ words x, v < 65536 := fun v h => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  have a := (x.bytes.getD (10 + 2 * i) 0).2; have b := (x.bytes.getD (10 + 2 * i + 1) 0).2
  rw [word_val]; omega
theorem pairs_getD (l : List ℕ) (i : ℕ) : (l.flatMap le16).getD (2 * i) 0 = .ofNat 256 (l.getD i 0) ∧
    (l.flatMap le16).getD (2 * i + 1) 0 = .ofNat 256 (l.getD i 0 / 256) := by
  induction l generalizing i with
  | nil => exact ⟨rfl, by simp⟩
  | cons v l ih => cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i => exact ih i
theorem pairs_length (l : List ℕ) : (l.flatMap le16).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.flatMap_cons, List.length_append, ih]; simp [le16]; omega
theorem words_of {x : B 816} {s : Bytes} {l : List ℕ} (e : x.bytes = s ++ l.flatMap le16) (hs : s.length = 10)
    (hl : l.length = 403) (lt : ∀ v ∈ l, v < 65536) : words x = l := by
  refine List.ext_getElem (by rw [words_length, hl]) fun i _ h => ?_
  have := lt _ (List.getElem_mem h)
  simp only [words, List.getElem_map, List.getElem_range]
  rw [word_val, e, List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hs,
    show 10 + 2 * i - 10 = 2 * i by omega, show 10 + 2 * i + 1 - 10 = 2 * i + 1 by omega, (pairs_getD l i).1, (pairs_getD l i).2,
    List.getD_eq_getElem _ _ h]
  simp only [Fin.val_ofNat]; omega
theorem le_digits {n : ℕ} (x : B n) : le x < 256 ^ n ∧ ∀ j : Fin n, le x / 256 ^ j.val % 256 = x j := by
  have e : le x = ∑ i ∈ range n, 256 ^ i * nth (fun i => (x i).val) i := by
    rw [le, sum_range]; exact sum_congr rfl fun i _ => by rw [nth_val, mul_comm]
  have b := nth_lt (B := 256) (by norm_num) fun i => (x i).2
  exact ⟨e ▸ sum_lt b n, fun j => by rw [e, digit_sum b j.2, nth_val]⟩
theorem signs_of {x : B 816} {l : Bytes} (f : Fin 80 → Bool) (e : x.bytes = bitPack 1 (fun i => (f i).toNat) ++ l) (i : Fin 80) :
    (le (B.take 10 x)).testBit i = f i := by
  have b := nth_lt (B := 2 ^ 1) (v := fun i => (f i).toNat) (by norm_num) fun i => Nat.lt_succ_of_le (Bool.toNat_le _)
  have s : le (B.take 10 x) = ∑ i : Fin 80, (f i).toNat * 2 ^ (1 * i.val) := by
    refine eq_of_digits (B := 256) (m := 10) (le_digits _).1 ?_ fun j hj => ?_
    · rw [bitPack_sum]; exact (sum_lt b 80).trans_eq (by norm_num)
    · rw [(le_digits (B.take 10 x)).2 ⟨j, hj⟩, B.take, slice_val, e, zero_add,
        List.getD_append _ _ _ _ (by rw [bitPack_length]; exact hj)]
      simp only [bitPack]
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn, Fin.val_ofNat]
  have := digit_sum b i.2
  rw [← bitPack_sum, ← s, nth_val, pow_one] at this
  rw [Nat.testBit_eq_decide_div_mod_eq, this]; cases f i <;> rfl
theorem stream_ext {x y : B 816} (w : words x = words y)
    (s : ∀ e < 80, (le (B.take 10 x)).testBit e = (le (B.take 10 y)).testBit e) : x = y := by
  have t : le (B.take 10 x) = le (B.take 10 y) := Nat.eq_of_testBit_eq fun e => by
    by_cases h : e < 80
    · exact s e h
    · have z (u : B 10) : (le u).testBit e = false := Nat.testBit_eq_false_of_lt ((le_digits u).1.trans_le
        ((show 256 ^ 10 = 2 ^ 80 by norm_num).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h))))
      rw [z, z]
  have g (j : ℕ) (hj : j < 816) : x.bytes.getD j 0 = y.bytes.getD j 0 := by
    refine Fin.ext ?_
    by_cases h : j < 10
    · have a := (le_digits (B.take 10 x)).2 ⟨j, h⟩; have b := (le_digits (B.take 10 y)).2 ⟨j, h⟩
      rw [B.take, slice_val, zero_add] at a b
      rw [← a, ← b]; exact congrArg (· / 256 ^ j % 256) t
    · have := congrArg (·[(j - 10) / 2]?) w
      simp only [words, List.getElem?_map, List.getElem?_range (show (j - 10) / 2 < 403 by omega), Option.map_some,
        Option.some.injEq, word_val] at this
      have a := (x.bytes.getD (10 + 2 * ((j - 10) / 2)) 0).2; have b := (y.bytes.getD (10 + 2 * ((j - 10) / 2)) 0).2
      rcases (by omega : j = 10 + 2 * ((j - 10) / 2) ∨ j = 10 + 2 * ((j - 10) / 2) + 1) with e | e <;> rw [← e] at this
      · rw [← e] at a b; omega
      · omega
  rw [← getD_bytes x, ← getD_bytes y]; exact funext fun i => g i i.2
end Rime.Mldsa87.Streamed
