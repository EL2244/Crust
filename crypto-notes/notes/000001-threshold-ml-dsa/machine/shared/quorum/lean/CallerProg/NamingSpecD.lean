import CallerProg.NamingSpecC
/-! Contracts: the lines of a text. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

/-- s holds the starts of the lines ls of t. -/
def Starts (s : Vec) (ls : List Bytes) : Prop := ∀ j ≤ ls.length, rd s j = (unlines (ls.take j)).length
theorem unlines_concat (ls : List Bytes) (l : Bytes) : unlines (ls ++ [l]) = unlines ls ++ l ++ [10] := by simp [unlines]
theorem unlines_last (ls : List Bytes) (h : ls ≠ []) : (unlines ls).getLast? = some 10 := by
  obtain ⟨a, l, rfl⟩ := List.eq_nil_or_concat ls |>.resolve_left h
  rw [List.concat_eq_append, unlines_concat, List.getLast?_concat]
theorem c_lines.spec (s t : Vec) (hs : s.size = 135) (ht : t.size < 2 ^ 32) (bt : Bnd t 256) : c_lines.Does O [] [s, t] fun r out =>
    r ≤ 134 ∧ (r = 0 → ∀ ls : List Bytes, ls ≠ [] → ls.length ≤ 134 → (∀ l ∈ ls, Plain l) → unlines ls ≠ t.toList) ∧
    (r ≠ 0 → ∃ ls : List Bytes, ls.length = r ∧ (∀ l ∈ ls, Plain l) ∧ unlines ls = t.toList ∧ Starts (out 0) ls) := by
  have last : t.toList.getLast? = some 10 ↔ t.size ≠ 0 ∧ rd t (t.size - 1) = 10 := by
    rw [List.getLast?_eq_getElem?, rd_eq]
    by_cases z : t.size = 0
    · simp [z, Array.eq_empty_of_size_eq_zero z]
    · simp [z, show t.size - 1 < t.size by omega]
  vc_start; vc
  vc_cut ok = bit (t.toList.getLast? = some 10)
  · vc
    · exact bit_congr (by rw [last]; exact ⟨fun h => ⟨by omega, h⟩, (·.2)⟩)
    · exact (bit_neg (by rw [last]; omega)).symm
  vc
  vc_split
  · have e : t.toList.getLast? = some 10 := bit_eq_one.1 (hcut ▸ hc)
    vc_for c ≤ 134 ∧ ∃ ls cur, t.toList.take i = unlines ls ++ cur ∧ 10 ∉ cur ∧ (∀ l ∈ ls, 10 ∉ l) ∧
      ok = bit (ls.length ≤ 134 ∧ ∀ j < i, Good t.toList j) ∧ (ls.length ≤ 134 → c = ls.length ∧ Starts s ls) ∧ (134 < ls.length → c = 134)
    · refine ⟨by omega, [], [], rfl, nofun, nofun, hc.trans (bit_pos (by simp)).symm, fun _ => ⟨rfl, fun j hj => ?_⟩, nofun⟩
      obtain rfl : j = 0 := by simpa using hj
      exact rd_wr_same (by omega)
    · obtain ⟨i0, ls, cur, i1, i2, i3, i4, i5, i6⟩ := inv
      have e1 : t.toList.take (i + 1) = unlines ls ++ cur ++ [rd t i] := by
        rw [List.take_add_one, i1, rd_eq]; simp [hi_i]
      have la := last.1 e
      have := @bit_le (ls.length ≤ 134 ∧ ∀ j < i, Good t.toList j) _
      vc_split
      · have g : Good t.toList i := .inl (by rw [getD_toList]; exact hc)
        have k : ∀ l ∈ ls ++ [cur], 10 ∉ l := by simp only [List.forall_mem_append, List.forall_mem_singleton]; exact ⟨i3, i2⟩
        rw [hc, ← unlines_concat] at e1
        vc
        · have z : ls.length < 134 := by omega
          obtain ⟨j1, j2⟩ := i5 (by omega)
          refine ⟨by omega, ls ++ [cur], [], by simpa using e1, nofun, k, i4.trans (bit_congr ?_), fun _ => ⟨by simp; omega, fun j hj => ?_⟩, by simp; omega⟩
          · rw [forall_lt_succ']; simp [g]; omega
          · rw [rd_wr]; split
            · rw [List.take_of_length_le (by simp; omega), ← e1]; simp; omega
            · rw [List.take_append_of_le_length (by simp at hj; omega)]; exact j2 j (by simp at hj; omega)
        · refine ⟨by omega, ls ++ [cur], [], by simpa using e1, nofun, k, (bit_neg fun h => ?_).symm, fun h => ?_, fun _ => by omega⟩
          · have := h.1; simp at this; have := (i5 (by omega)).1; omega
          · simp at h; have := (i5 (by omega)).1; omega
      · have : i + 1 < t.size := by
          have : i ≠ t.size - 1 := fun h => hc (h ▸ la.2)
          omega
        vc
        refine ⟨i0, ls, cur ++ [rd t i], by rw [e1, List.append_assoc], by simp [i2]; omega, i3, ?_, i5, i6⟩
        rw [hok, i4, band, band, band]
        refine bit_congr ?_
        rw [forall_lt_succ']
        unfold Good; simp only [getD_toList, and_assoc]
        exact and_congr_right fun _ => and_congr_right fun _ => by omega
    · obtain ⟨i0, ls, cur, i1, i2, i3, i4, i5, i6⟩ := inv
      have := @bit_le (ls.length ≤ 134 ∧ ∀ j < t.size, Good t.toList j) _
      rw [List.take_of_length_le (by simp)] at i1
      obtain rfl : cur = [] := by
        cases h : cur.getLast? with
        | none => simpa using h
        | some y => rw [i1, List.getLast?_append, h] at e; exact absurd (List.mem_of_getLast? h) (by simp at e; exact e ▸ i2)
      rw [List.append_nil] at i1
      have g := good_iff ls i3
      rw [← i1, length_toList'] at g
      vc
      refine ⟨by split <;> omega, fun h ls' h0 h1 h2 h3 => ?_, fun h => ?_⟩
      · obtain rfl := unlines_inj (fun l m => (h2 l m).line) i3 (h3.trans i1)
        rw [bit_pos ⟨h1, g.2 h2⟩] at i4
        rw [if_pos i4, (i5 h1).1] at h; exact h0 (List.length_eq_zero_iff.1 h)
      · have o : ok = 1 := by split at h <;> omega
        obtain ⟨y1, y2⟩ := bit_eq_one.1 (i4 ▸ o)
        exact ⟨ls, by rw [if_pos o, (i5 y1).1], g.1 y2, i1.symm, (i5 y1).2⟩
  · vc
    refine ⟨by split <;> omega, fun _ ls h0 _ _ h3 => hc ?_, fun h => absurd (ite_self 0) h⟩
    rw [hcut, bit_pos (h3 ▸ unlines_last ls h0)]
theorem Starts.line {s t : Vec} {ls : List Bytes} (h : Starts s ls) (e : unlines ls = t.toList) {i : Nat} (hi : i < ls.length) :
    rd s (i + 1) = rd s i + (ls.getD i []).length + 1 ∧ rd s (i + 1) ≤ t.size ∧
      ∀ o n, o + n ≤ (ls.getD i []).length → (slice t (rd s i + o) n).toList = cut (ls.getD i []) o n := by
  have g : ls.getD i [] = ls[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have a : ls.take (i + 1) = ls.take i ++ [ls[i]] := by rw [List.take_add_one]; simp [hi]
  have b : t.toList = unlines (ls.take i) ++ (ls[i] ++ 10 :: unlines (ls.drop (i + 1))) := by
    rw [← unlines_cons, ← List.flatMap_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]; exact e.symm
  have c := congrArg List.length b
  rw [g, h (i + 1) hi, h i (by omega), a, unlines_concat]
  refine ⟨by simp; omega, by simp at c ⊢; omega, fun o n k => ?_⟩
  rw [toList_slice, b, ← List.drop_drop, List.drop_left, cut, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
end Threshold.CCode
