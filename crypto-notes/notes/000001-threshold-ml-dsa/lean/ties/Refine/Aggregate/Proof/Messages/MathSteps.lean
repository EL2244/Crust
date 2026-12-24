import Refine.Aggregate.Proof.Messages.MathCode
open Aggregate.Iop.MessageClaim

open Aggregate.Iop.MessageClaim

namespace Refine.Aggregate.Codes

def padM (w : List W) (len : ℕ) : List W :=
  let w1 := w.set (len / 8) (w.getD (len / 8) 0 ^^^ 0x1f#64 <<< (8 * (len % 8)))
  if len ≤ 71 then w1.set 8 (w1.getD 8 0 ^^^ 0x80#64 <<< 56)
  else (w1.set 25 (w1.getD 25 0 ^^^ 0x80#64 <<< 56)).set 26 (BitVec.allOnes 64)

theorem getD_set (w : List W) (a i : ℕ) (x : W) (ha : a < w.length) :
    (w.set a x).getD i 0 = if i = a then x else w.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases c : a = i
  · simp [c, c ▸ ha]
  · simp [c, Ne.symm c]

theorem padM_length (w : List W) (len : ℕ) : (padM w len).length = w.length := by
  unfold padM
  split_ifs <;> simp

theorem padM_getD (w : List W) (len i : ℕ) (hw : w.length = 27) (h26 : w.getD 26 0 = 0) (hl : len ≤ 207) :
    (padM w len).getD i 0 = w.getD i 0 ^^^ padW len i := by
  have h8 : len / 8 < w.length := by omega
  have key : ∀ j, (w.set (len / 8) (w.getD (len / 8) 0 ^^^ 0x1f#64 <<< (8 * (len % 8)))).getD j 0 =
      w.getD j 0 ^^^ (if j = len / 8 then 0x1f#64 <<< (8 * (len % 8)) else 0) := by
    intro j
    rw [getD_set _ _ _ _ h8]
    split_ifs with c
    · rw [c]
    · exact BitVec.xor_zero.symm
  unfold padM padW
  rw [← BitVec.xor_assoc, ← key]
  have h26' := key 26
  rw [if_neg (by omega), h26] at h26'
  have hw' : (w.set (len / 8) (w.getD (len / 8) 0 ^^^ 0x1f#64 <<< (8 * (len % 8)))).length = 27 := by
    simpa using hw
  generalize w.set (len / 8) (w.getD (len / 8) 0 ^^^ 0x1f#64 <<< (8 * (len % 8))) = v at h26' hw'
  by_cases c : len ≤ 71
  · simp only [if_pos c]
    rw [getD_set _ _ _ _ (by omega)]
    split_ifs with d
    · rw [d]
    · exact BitVec.xor_zero.symm
  · simp only [if_neg c]
    rw [getD_set _ _ _ _ (by simp; omega), getD_set _ _ _ _ (by omega)]
    split_ifs with d e e
    · omega
    · rw [d, h26']; simp
    · rw [e]
    · exact BitVec.xor_zero.symm

theorem padM_eq_selWords (w : List W) (m : List Aggregate.Iop.MessageClaim.Octet) (hw : w.length = 27) (hm : m.length ≤ 207)
    (hb : ∀ i < 27, w.getD i 0 = bodyW m i) : padM w m.length = selWords m := by
  have h26 : w.getD 26 0 = 0 := by rw [hb 26 (by omega), bodyW_of_le m 26 (by unfold nw; omega)]
  rw [selWords_eq m hm]
  apply List.ext_getElem
  · simp [padM_length, hw]
  · intro i h1 h2
    have hi : i < 27 := by simpa using h2
    rw [← List.getD_eq_getElem _ 0 h1, padM_getD w _ i hw h26 hm, hb i hi]
    simp

theorem cutW_take (len k : ℕ) (ws : List W) (hk : nw len ≤ k) : cutW len (ws.take k) = cutW len ws := by
  unfold cutW
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show i < k by omega)]

theorem cut_whole (pre : List W) (h : W) (x : List W) (len : ℕ) (hx : nw len ≤ x.length)
    (h8 : len % 8 = 0) : (pre ++ [h] ++ x).take (pre.length + 1 + nw len) = pre ++ h :: cutW len x := by
  have e : cutW len x = x.take (nw len) := by
    apply List.ext_getElem
    · simp [cutW, hx]
    · intro i h1 h2
      have hi : i < nw len := by simpa [cutW] using h1
      simp [cutW, h8, List.getElem?_eq_getElem (show i < x.length by omega)]
  rw [e, show pre.length + 1 + nw len = (pre ++ [h]).length + nw len by simp, List.take_length_add_append]
  simp

theorem cut_masked (pre : List W) (h : W) (x : List W) (len : ℕ) (hx : nw len ≤ x.length)
    (h8 : len % 8 ≠ 0) :
    let c := (pre ++ [h] ++ x).take (pre.length + 1 + nw len)
    c.length = pre.length + 1 + nw len ∧
      c.set (c.length - 1) (c.getD (c.length - 1) 0 &&& maskW len) = pre ++ h :: cutW len x := by
  intro c
  have hn : 0 < nw len := by unfold nw; omega
  have e : c = pre ++ h :: x.take (nw len) := by
    show List.take _ _ = _
    rw [show pre.length + 1 + nw len = (pre ++ [h]).length + nw len by simp, List.take_length_add_append]
    simp
  have hl : c.length = pre.length + 1 + nw len := by rw [e]; simp; omega
  refine ⟨hl, ?_⟩
  rw [hl, show pre.length + 1 + nw len - 1 = pre.length + 1 + (nw len - 1) by omega, e, getD_body,
    List.set_append_right _ _ (by omega),
    show pre.length + 1 + (nw len - 1) - pre.length = (nw len - 1) + 1 by omega, List.set_cons_succ]
  congr 2
  apply List.ext_getElem
  · simp [cutW, hx]
  · intro i h1 h2
    have hi : i < nw len := by simpa [cutW] using h2
    have hi' : i < x.length := by omega
    simp only [cutW, List.getElem_map, List.getElem_range, List.getElem_set, List.getElem_take]
    by_cases d : i + 1 = nw len
    · rw [if_pos (by omega), if_pos ⟨d, h8⟩, show nw len - 1 = i by omega]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
    · rw [if_neg (by omega), if_neg fun y => d y.1, List.getD_eq_getElem _ _ hi']

theorem pushM_empty (len : ℕ) (ws : List W) (hl : len ≤ 207) :
    pushM emptyM len ws = ⟨0, headW 1 len :: cutW len ws, [0], nw len, false⟩ := by
  have := headW_len 1 len (by norm_num) hl
  simp only [pushM, emptyM, fresh, grown, List.getLast?_nil, List.nil_append, List.getD_cons_zero, this]
  simp

theorem one_steps (m : List Aggregate.Iop.MessageClaim.Octet) (count : ℕ) (h0 : 0 < count) :
    { endedM ⟨0, (headW 1 m.length + BitVec.ofNat 64 (count - 1)) :: chunks8 m, [0], nw m.length, false⟩
      with count := count } = oneM m count := by
  rw [headW_add, show 1 + (count - 1) = count by omega, oneM, if_neg (by omega)]
  simp [endedM]

end Refine.Aggregate.Codes
