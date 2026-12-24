import Refine.Aggregate.Statement.Codes
open Aggregate.Iop.MessageClaim

open Finset Aggregate.Iop.MessageClaim

namespace Refine.Aggregate.Codes

def leW (f : ℕ → ℕ) : W := BitVec.ofNat 64 (∑ k ∈ range 8, f k % 256 * 256 ^ k)

def padW (len i : ℕ) : W :=
  (if i = len / 8 then 0x1f#64 <<< (8 * (len % 8)) else 0) ^^^
    (if len ≤ 71 then (if i = 8 then 0x80#64 <<< 56 else 0)
     else if i = 25 then 0x80#64 <<< 56 else if i = 26 then BitVec.allOnes 64 else 0)

def maskW (len : ℕ) : W := (1#64 <<< (8 * (len % 8))) - 1#64

def cutW (len : ℕ) (ws : List W) : List W :=
  (List.range (nw len)).map fun i =>
    if i + 1 = nw len ∧ len % 8 ≠ 0 then ws.getD i 0 &&& maskW len else ws.getD i 0

theorem leSum_lt (f : ℕ → ℕ) (n : ℕ) : ∑ k ∈ range n, f k % 256 * 256 ^ k < 256 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have h : f n % 256 ≤ 255 := by omega
    have := Nat.mul_le_mul_right (256 ^ n) h
    omega

theorem leSum_bit (f : ℕ → ℕ) (n j : ℕ) : (∑ k ∈ range n, f k % 256 * 256 ^ k).testBit j =
    (decide (j < 8 * n) && (f (j / 8)).testBit (j % 8)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := leSum_lt f n
    have e : (256 : ℕ) ^ n = 2 ^ (8 * n) := by rw [pow_mul]; norm_num
    rw [sum_range_succ, e, add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ (e ▸ h)]
    split_ifs with c
    · rw [ih]
      have : j < 8 * (n + 1) := by omega
      simp [c, this]
    · rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow]
      by_cases d : j < 8 * (n + 1)
      · have a : j / 8 = n := by omega
        have b : j - 8 * n = j % 8 := by omega
        have b' : j % 8 < 8 := by omega
        simp [d, a, b, b']
      · have b' : ¬ j - 8 * n < 8 := by omega
        simp [d, b']

theorem leW_bit (f : ℕ → ℕ) (j : ℕ) :
    (leW f).getLsbD j = (decide (j < 64) && (f (j / 8)).testBit (j % 8)) := by
  unfold leW
  rw [BitVec.getLsbD_ofNat, leSum_bit]
  by_cases h : j < 64 <;> simp [h]

theorem leW_congr {f g : ℕ → ℕ} (h : ∀ k < 8, f k % 256 = g k % 256) : leW f = leW g := by
  unfold leW
  congr 1
  exact sum_congr rfl fun k hk => by rw [h k (mem_range.mp hk)]

theorem leW_byte (f : ℕ → ℕ) (k : ℕ) (hk : k < 8) : (leW f).toNat / 256 ^ k % 256 = f k % 256 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have e : (256 : ℕ) ^ k = 2 ^ (8 * k) := by rw [pow_mul]; norm_num
  rw [e, show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, ← BitVec.getLsbD, leW_bit]
  by_cases h : j < 8
  · have a : (j + 8 * k) / 8 = k := by omega
    have b : (j + 8 * k) % 8 = j := by omega
    have c : j + 8 * k < 64 := by omega
    simp [h, a, b, c]
  · simp [h]

theorem chunks8_length (m : List Aggregate.Iop.MessageClaim.Octet) : (chunks8 m).length = nw m.length := by
  induction m using chunks8.induct with
  | case1 => simp [chunks8, nw]
  | case2 b rest ih =>
    rw [chunks8, List.length_cons, ih]
    simp only [nw, List.length_drop, List.length_cons]
    omega

theorem leWord_take (m : List Aggregate.Iop.MessageClaim.Octet) : leWord (m.take 8) = leW fun k => (m.getD k 0).val := by
  unfold leWord leW
  congr 1
  have hl : (m.take 8).length ≤ 8 := by simp
  rw [← sum_subset (range_subset_range.mpr hl)]
  · refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    have h8 : k < 8 := by omega
    rw [Nat.mod_eq_of_lt (m.getD k 0).isLt]
    simp [List.getD_eq_getElem?_getD, h8]
  · intro k h8 hk
    have h8 := mem_range.mp h8
    have : m.length ≤ k := by
      simp only [mem_range, List.length_take] at hk
      omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

theorem bodyW_eq (m : List Aggregate.Iop.MessageClaim.Octet) (i : ℕ) : bodyW m i = leW fun k => (m.getD (8 * i + k) 0).val := by
  unfold bodyW
  induction m using chunks8.induct generalizing i with
  | case1 => simp [chunks8, leW]
  | case2 b rest ih =>
    rw [chunks8]
    cases i with
    | zero => simpa using leWord_take (b :: rest)
    | succ i =>
      rw [List.getD_cons_succ, ih]
      congr 1
      funext k
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 3
      omega

theorem chunks8_eq (m : List Aggregate.Iop.MessageClaim.Octet) : chunks8 m = (List.range (nw m.length)).map (bodyW m) := by
  apply List.ext_getElem
  · simp [chunks8_length]
  · intro i h1 h2
    simp [bodyW, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem bodyW_bit (m : List Aggregate.Iop.MessageClaim.Octet) (i j : ℕ) :
    (bodyW m i).getLsbD j = (decide (j < 64) && (m.getD (8 * i + j / 8) 0).val.testBit (j % 8)) := by
  rw [bodyW_eq, leW_bit]

theorem bodyW_of_le (m : List Aggregate.Iop.MessageClaim.Octet) (i : ℕ) (h : nw m.length ≤ i) : bodyW m i = 0 := by
  unfold bodyW
  rw [← chunks8_length] at h
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem bodyW_byte (m : List Aggregate.Iop.MessageClaim.Octet) (i k : ℕ) (hk : k < 8) :
    (bodyW m i).toNat / 256 ^ k % 256 = (m.getD (8 * i + k) 0).val := by
  rw [bodyW_eq, leW_byte _ _ hk, Nat.mod_eq_of_lt (m.getD _ 0).isLt]

theorem chunks8_inj {m m' : List Aggregate.Iop.MessageClaim.Octet} (hl : m.length = m'.length) (h : chunks8 m = chunks8 m') :
    m = m' := by
  apply List.ext_getElem hl
  intro p h1 h2
  have a := bodyW_byte m (p / 8) (p % 8) (by omega)
  have b := bodyW_byte m' (p / 8) (p % 8) (by omega)
  have e : bodyW m (p / 8) = bodyW m' (p / 8) := by unfold bodyW; rw [h]
  rw [e, b, show 8 * (p / 8) + p % 8 = p by omega] at a
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at a
  exact Fin.ext a.symm

theorem selWords_length (m : List Aggregate.Iop.MessageClaim.Octet) : (selWords m).length = 27 := by
  simp only [selWords, List.length_append, List.length_take, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

theorem bit_1f (t : ℕ) : Nat.testBit 0x1f t = decide (t < 5) :=
  Nat.testBit_two_pow_sub_one 5 t

theorem bit_80 (t : ℕ) : Nat.testBit 0x80 t = decide (7 = t) :=
  Nat.testBit_two_pow (n := 7) (m := t)

theorem padW_bit (len i j : ℕ) (hj : j < 64) : (padW len i).getLsbD j =
    (decide (i = len / 8 ∧ 8 * (len % 8) ≤ j ∧ j < 8 * (len % 8) + 5) ^^
      decide (if len ≤ 71 then i = 8 ∧ j = 63 else (i = 25 ∧ j = 63) ∨ i = 26)) := by
  unfold padW
  rw [BitVec.getLsbD_xor]
  have a : ∀ s, (0x1f#64 <<< s).getLsbD j = decide (s ≤ j ∧ j < s + 5) := by
    intro s
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, bit_1f, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  have b : (0x80#64 <<< 56).getLsbD j = decide (j = 63) := by
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, bit_80, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  congr 1
  · split_ifs with h
    · rw [a]; simp [h]
    · simp [h]
  · split_ifs with h h1 h2 h3
    · rw [b]; simp [h1]
    · simp [h1]
    · rw [b]; simp [h2]
    · rw [BitVec.getLsbD_allOnes]; simp [h3, hj]
    · simp [h2, h3]

theorem getD_of_le (m : List Aggregate.Iop.MessageClaim.Octet) (p : ℕ) (h : m.length ≤ p) : m.getD p 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem msgPad_bit (m : List Aggregate.Iop.MessageClaim.Octet) (hm : m.length ≤ 207) (p t : ℕ) (ht : t < 8) :
    ((msgPad m).getD p 0).val.testBit t = ((m.getD p 0).val.testBit t ^^ (decide (p = m.length ∧ t < 5) ^^
      decide (p = (if m.length ≤ 71 then 71 else 207) ∧ t = 7))) := by
  have hn : (64 + m.length + 1 + 135) / 136 * 136 - 64 = (if m.length ≤ 71 then 71 else 207) + 1 := by
    split_ifs <;> omega
  have hl : m.length ≤ (if m.length ≤ 71 then 71 else 207) := by split_ifs <;> omega
  unfold msgPad
  simp only [hn]
  generalize (if m.length ≤ 71 then 71 else 207) = n at hl
  by_cases hp : p < n + 1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
    simp only [Option.map_some, Option.getD_some, Fin.val_ofNat]
    refine (Nat.testBit_mod_two_pow _ 8 t).trans ?_
    rw [Nat.testBit_xor, ← Bool.xor_assoc]
    simp only [ht, decide_true, Bool.true_and]
    congr 1
    · split_ifs with h1 h2
      · have : p ≠ m.length := by omega
        simp [this]
      · rw [getD_of_le m p (by omega), bit_1f]; simp [h2]
      · rw [getD_of_le m p (by omega)]; simp [h2]
    · split_ifs with h1
      · rw [bit_80]
        have : p = n := by omega
        simp [this, eq_comm]
      · have : p ≠ n := by omega
        simp [this]
  · rw [getD_of_le _ p (by simp; omega), getD_of_le m p (by omega)]
    have a : p ≠ m.length := by omega
    have b : p ≠ n := by omega
    simp [a, b]

theorem sw_low (m : List Aggregate.Iop.MessageClaim.Octet) (i : ℕ) (hi : i < 26) : sw m i = bodyW (msgPad m) i := by
  unfold sw selWords bodyW
  generalize chunks8 (msgPad m) = w
  have hl : i < (List.take 26 (w ++ List.replicate (26 - w.length) 0)).length := by
    simp only [List.length_take, List.length_append, List.length_replicate]
    omega
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hl, List.getElem?_take_of_lt hi]
  by_cases h : i < w.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := w) (by omega),
      List.getElem?_replicate]
    split_ifs <;> rfl

theorem sw_top (m : List Aggregate.Iop.MessageClaim.Octet) : sw m 26 = if 71 < m.length then BitVec.allOnes 64 else 0 := by
  unfold sw selWords
  generalize chunks8 (msgPad m) = w
  have hl : (List.take 26 (w ++ List.replicate (26 - w.length) 0)).length = 26 := by
    simp only [List.length_take, List.length_append, List.length_replicate]
    omega
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hl]
  rfl

theorem sw_eq (m : List Aggregate.Iop.MessageClaim.Octet) (hm : m.length ≤ 207) (i : ℕ) (hi : i < 27) :
    sw m i = bodyW m i ^^^ padW m.length i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_xor, padW_bit _ _ _ hj]
  by_cases h : i < 26
  · rw [sw_low m i h, bodyW_bit, bodyW_bit, msgPad_bit m hm _ _ (by omega)]
    simp only [hj, decide_true, Bool.true_and]
    congr 2
    · rw [decide_eq_decide]; omega
    · rw [decide_eq_decide]; split_ifs <;> omega
  · obtain rfl : i = 26 := by omega
    rw [sw_top, bodyW_of_le m 26 (by unfold nw; omega)]
    have a : ¬ 26 = m.length / 8 := by omega
    by_cases c : 71 < m.length
    · have : ¬ m.length ≤ 71 := by omega
      rw [if_pos c, BitVec.getLsbD_allOnes]
      simp [a, this, hj]
    · have : m.length ≤ 71 := by omega
      simp [a, c, this]

theorem selWords_eq (m : List Aggregate.Iop.MessageClaim.Octet) (hm : m.length ≤ 207) :
    selWords m = (List.range 27).map fun i => bodyW m i ^^^ padW m.length i := by
  apply List.ext_getElem
  · simp [selWords_length]
  · intro i h1 h2
    have hi : i < 27 := by simpa using h2
    have := sw_eq m hm i hi
    simp only [sw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
    simp [this]

theorem cutW_length (len : ℕ) (ws : List W) : (cutW len ws).length = nw len := by
  simp [cutW]

theorem maskW_bit (len j : ℕ) (hj : j < 64) : (maskW len).getLsbD j = decide (j < 8 * (len % 8)) := by
  have : len % 8 < 8 := by omega
  unfold maskW
  generalize len % 8 = r at this
  interval_cases r <;> interval_cases j <;> rfl

theorem bodyW_mask (m : List Aggregate.Iop.MessageClaim.Octet) (i : ℕ) (h : i + 1 = nw m.length ∧ m.length % 8 ≠ 0) :
    bodyW m i &&& maskW m.length = bodyW m i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, maskW_bit _ _ hj, bodyW_bit]
  by_cases c : j < 8 * (m.length % 8)
  · simp [c]
  · rw [getD_of_le m _ (by unfold nw at h; omega)]
    simp

theorem cutW_selWords (m : List Aggregate.Iop.MessageClaim.Octet) (hm : m.length ≤ 207) : cutW m.length (selWords m) = chunks8 m := by
  rw [chunks8_eq]
  unfold cutW
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have e : (selWords m).getD i 0 = _ := sw_eq m hm i (by unfold nw at hi; omega)
  rw [e]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  split_ifs with h
  · rw [← bodyW_mask m i h, BitVec.getLsbD_and, BitVec.getLsbD_xor, bodyW_mask m i h,
      padW_bit _ _ _ hj, ← bodyW_mask m i h, BitVec.getLsbD_and, maskW_bit _ _ hj]
    by_cases c : j < 8 * (m.length % 8)
    · have a : ¬ (i = m.length / 8 ∧ 8 * (m.length % 8) ≤ j ∧ j < 8 * (m.length % 8) + 5) := by omega
      have b : ¬ (if m.length ≤ 71 then i = 8 ∧ j = 63 else (i = 25 ∧ j = 63) ∨ i = 26) := by
        unfold nw at hi
        split_ifs <;> omega
      simp only [a, b, decide_false, Bool.xor_false, c, decide_true, Bool.and_true]
    · simp [c]
  · rw [BitVec.getLsbD_xor, padW_bit _ _ _ hj]
    unfold nw at hi h
    have a : ¬ (i = m.length / 8 ∧ 8 * (m.length % 8) ≤ j ∧ j < 8 * (m.length % 8) + 5) := by omega
    have b : ¬ (if m.length ≤ 71 then i = 8 ∧ j = 63 else (i = 25 ∧ j = 63) ∨ i = 26) := by
      split_ifs <;> omega
    simp only [a, b, decide_false, Bool.xor_false]

theorem cutW_append (m : List Aggregate.Iop.MessageClaim.Octet) (rest : List W) : cutW m.length (chunks8 m ++ rest) = chunks8 m := by
  conv_rhs => rw [chunks8_eq]
  unfold cutW
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have e : (chunks8 m ++ rest).getD i 0 = bodyW m i := by
    unfold bodyW
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [chunks8_length]; exact hi)]
  rw [e]
  split_ifs with h
  · exact bodyW_mask m i h
  · rfl

end Refine.Aggregate.Codes
