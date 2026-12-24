import Aggregate.Circuit.Proof.Shake.Lane

namespace Aggregate.Circuit.Rounds.Shake

open Aggregate.Circuit Aggregate.Circuit.Rounds.Zerocheck Aggregate.Circuit.Compact

theorem laneOf_ext {v w : W} (h : ∀ z < 64, v.getLsbD z = w.getLsbD z) : v = w :=
  BitVec.eq_of_getLsbD_eq fun z hz => h z hz

theorem bytesToBits_lanesBytes_getD (f : ℕ → W) (n i : ℕ) :
    (bytesToBits (lanesBytes f n)).getD i false =
      if i < 64 * n then (f (i / 64)).getLsbD (i % 64) else false := by
  rw [bytesToBits_getD]
  split_ifs with h
  · rw [lanesBytes_getD _ _ _ (by omega), wordBytes_testBit _ _ _ (by omega) (by omega)]
    congr 2 <;> omega
  · rw [List.getD_eq_default _ _ (by rw [lanesBytes_length]; omega)]
    simp

theorem laneOf_lanesBytes (f : ℕ → W) {n l : ℕ} (hl : l < n) : laneOf (lanesBytes f n) l = f l := by
  refine laneOf_ext fun z hz => ?_
  rw [laneOf_getLsbD _ _ _ hz, lanesBytes_getD _ _ _ (by omega),
    wordBytes_testBit _ _ _ (by omega) (by omega), show (8 * l + z / 8) / 8 = l by omega,
    show 8 * ((8 * l + z / 8) % 8) + z % 8 = z by omega]

theorem laneOf_append (a b : List Octet) {k : ℕ} (ha : a.length = 8 * k) (l : ℕ) :
    laneOf (a ++ b) l = if l < k then laneOf a l else laneOf b (l - k) := by
  refine laneOf_ext fun z hz => ?_
  split_ifs with h
  · rw [laneOf_getLsbD _ _ _ hz, laneOf_getLsbD _ _ _ hz, List.getD_append _ _ _ _ (by omega)]
  · rw [laneOf_getLsbD _ _ _ hz, laneOf_getLsbD _ _ _ hz, List.getD_append_right _ _ _ _ (by omega)]
    congr 3; omega

theorem lanesBytes_take (f : ℕ → W) {k n : ℕ} (h : k ≤ n) :
    (lanesBytes f n).take (8 * k) = lanesBytes f k := by
  refine list_ext_getD 0 (by rw [List.length_take, lanesBytes_length, lanesBytes_length]; omega)
    fun p hp => ?_
  rw [List.length_take, lanesBytes_length] at hp
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD,
    lanesBytes_getD _ _ _ (by omega), lanesBytes_getD _ _ _ (by omega)]

theorem lanesBytes_congr {f g : ℕ → W} {n : ℕ} (h : ∀ l < n, f l = g l) :
    lanesBytes f n = lanesBytes g n := by
  unfold lanesBytes
  refine List.flatMap_congr fun l hl => ?_
  rw [h l (List.mem_range.1 hl)]

theorem bv_0x1F_shift (s z : ℕ) (hz : z < 64) :
    (0x1F#64 <<< s).getLsbD z = (decide (s ≤ z) && decide (z < s + 5)) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    show (0x1F : ℕ) = 2 ^ 5 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
  by_cases h1 : z < s
  · simp [h1, hz] <;> omega
  · simp only [h1, hz, decide_true, decide_false, Bool.not_false, Bool.true_and,
      show z - s < 64 by omega, show s ≤ z by omega]
    exact decide_eq_decide.2 (by omega)

theorem bv_0x80_shift (z : ℕ) (hz : z < 64) :
    (0x80#64 <<< 56).getLsbD z = decide (z = 63) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, show (0x80 : ℕ) = 2 ^ 7 by norm_num,
    Nat.testBit_two_pow]
  by_cases h1 : z < 56
  · simp [h1, hz] <;> omega
  · simp only [h1, hz, decide_true, decide_false, Bool.not_false, Bool.true_and,
      show z - 56 < 64 by omega]
    exact decide_eq_decide.2 (by omega)

theorem laneOf_padBytes (m : List Octet) (l : ℕ) :
    laneOf (padBytes m) l = laneOf m l ^^^
      (if l = m.length / 8 then 0x1F#64 <<< (8 * (m.length % 8)) else 0#64) ^^^
      (if l + 1 = 17 * nBlocks m then 0x80#64 <<< 56 else 0#64) := by
  have hlt : m.length < 136 * nBlocks m := by unfold nBlocks; omega
  refine laneOf_ext fun z hz => ?_
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, laneOf_getLsbD _ _ _ hz, laneOf_getLsbD _ _ _ hz]
  have e1 : (if l = m.length / 8 then 0x1F#64 <<< (8 * (m.length % 8)) else 0#64).getLsbD z =
      decide (l = m.length / 8 ∧ 8 * (m.length % 8) ≤ z ∧ z < 8 * (m.length % 8) + 5) := by
    split_ifs with h
    · rw [bv_0x1F_shift _ _ hz]; simp [h]
    · simp [h]
  have e2 : (if l + 1 = 17 * nBlocks m then 0x80#64 <<< 56 else 0#64).getLsbD z =
      decide (l + 1 = 17 * nBlocks m ∧ z = 63) := by
    split_ifs with h
    · rw [bv_0x80_shift _ hz]; simp [h]
    · simp [h]
  rw [e1, e2]
  by_cases hp : 8 * l + z / 8 < 136 * nBlocks m
  · rw [padBytes_getD _ _ hp, padByte_testBit _ _ _ (by omega)]
    by_cases hm : 8 * l + z / 8 < m.length
    · rw [if_pos hm, decide_eq_false (show ¬ (l = m.length / 8 ∧ 8 * (m.length % 8) ≤ z ∧
          z < 8 * (m.length % 8) + 5) by omega),
        decide_eq_false (show ¬ (l + 1 = 17 * nBlocks m ∧ z = 63) by omega)]
      simp
    · rw [if_neg hm, List.getD_eq_default _ _ (by omega)]
      simp only [Fin.val_zero, Nat.zero_testBit, Bool.false_xor]
      have k1 : (8 * l + z / 8 = m.length ∧ z % 8 < 5) ↔
          (l = m.length / 8 ∧ 8 * (m.length % 8) ≤ z ∧ z < 8 * (m.length % 8) + 5) := by omega
      have k2 : (8 * l + z / 8 + 1 = 136 * nBlocks m ∧ z % 8 = 7) ↔
          (l + 1 = 17 * nBlocks m ∧ z = 63) := by omega
      simp only [decide_eq_decide.2 k1, decide_eq_decide.2 k2]
  · rw [List.getD_eq_default _ _ (by rw [padBytes_length]; omega),
      List.getD_eq_default _ _ (by omega),
      decide_eq_false (show ¬ (l = m.length / 8 ∧ 8 * (m.length % 8) ≤ z ∧
          z < 8 * (m.length % 8) + 5) by omega),
      decide_eq_false (show ¬ (l + 1 = 17 * nBlocks m ∧ z = 63) by omega)]
    simp

end Aggregate.Circuit.Rounds.Shake
