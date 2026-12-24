import NistP.Small.Aeneas.Portable.Loops
/-! # scan -/
namespace NistP.Small.Aeneas.Port
open _root_.Aeneas _root_.Aeneas.Std WP fastp

variable {L : Usize}

def cell (s : Std.Array (Std.Array U64 2#usize) L) (l k : ℕ) : ℕ := ((s.val.map fun a => nl a.val).getD l []).getD k 0

theorem mask_spec (index : U64) (i : Usize) (h : index.val < 2 ^ 15) (hi : i.val < 4096) :
    modulus.array 4#usize core.marker.CopyU64 core.default.DefaultU64 (words.scan.closure.Insts.CoreOpsFunctionFnTupleUsizeU64 L) (index, i)
      ⦃ a => ∀ k < 4, (a.val[k]!).val = if index.val = 4 * i.val + k then ones else 0 ⦄ := by
  refine array_spec 4#usize _ _ _ _ (fun k (r : U64) => r.val = if index.val = 4 * i.val + k then ones else 0) (by simp) ?_
  intro k hk
  simp only [words.scan.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
  step*
  all_goals
    have e4 : i4.val = 4 * i.val + k.val := by rw [i4_post, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]; scalar_tac
    have lt : i5.val < 2 ^ 15 := by rw [i5_post, UScalar.val_xor]; exact Nat.xor_lt_two_pow h (by scalar_tac)
    have e7 : i7.val = if index.val = 4 * i.val + k.val then 1 else 0 := by
      rw [i7_post, i6_post, top_pred _ (by omega), i5_post, UScalar.val_xor, e4]; simp
  · split at e7 <;> omega
  · rw [r_post, i8_post, e7]; split <;> simp

theorem group_spec (hL : L.val ≤ 9) (n : Usize) (hn : n.val = 2 * L.val) (s0) (g : Slice U64) (hg : g.length = 4 * L.val) (m : Std.Array U64 4#usize) :
    words.scan_loop0_loop0 (L := L) ⟨0#usize, n⟩ s0 g m ⦃ s => ∀ l < L.val, ∀ k < 2,
      cell s l k = cell s0 l k ||| ((g.val[4 * l + k]!).val &&& (m.val[k]!).val ||| (g.val[4 * l + 2 + k]!).val &&& (m.val[2 + k]!).val) ⦄ := by
  unfold words.scan_loop0_loop0
  apply for_spec _ fun j s => ∀ l < L.val, ∀ k < 2, cell s l k = if 2 * l + k < j then
    cell s0 l k ||| ((g.val[4 * l + k]!).val &&& (m.val[k]!).val ||| (g.val[4 * l + 2 + k]!).val &&& (m.val[2 + k]!).val) else cell s0 l k
  · rintro j _ s hj - e h
    simp only [words.scan_loop0_loop0.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, fun l hl q hq => ?_⟩
    have li : i.val < s.val.length := by scalar_tac
    have get (l q) : cell (index_mut_back a2) l q = if l = i.val ∧ q = k.val then i14.val else cell s l q := by
      simp only [cell, index_mut_back_post, Std.Array.set_val_eq, List.map_set, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_map, li]
      by_cases c : i.val = l
      · subst c
        simp [a2_post, a1_post, nl, List.getElem?_set, li, show k.val < 2 by omega, eq_comm]
        split <;> simp [List.getElem?_eq_getElem li]
      · simp [c, Ne.symm c]
    have old : cell s i.val k.val = i13.val := by simp [cell, nl, List.getElem?_eq_getElem li, i13_post, a_post, show k.val < 2 by omega]
    rw [get]
    split
    · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
      have := h _ hl _ hq
      rw [if_neg (by omega), old] at this
      rw [if_pos (by omega), i14_post, UScalar.val_or, i12_post, UScalar.val_or, i5_post, i11_post, UScalar.val_and, UScalar.val_and, ← this, ← i1_post, ← i6_post, ← i2_post, ← i7_post,
        ← i9_post, getElem!_pos g.val i2.val (by scalar_tac), getElem!_pos g.val i7.val (by scalar_tac), getElem!_pos m.val k.val (by scalar_tac), getElem!_pos m.val i9.val (by scalar_tac),
        i3_post, i4_post, i8_post, i10_post]
    · rw [h l hl q hq]; exact if_congr (by omega) rfl rfl
  · rintro s _ e h
    simp only [words.scan_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun l hl k hk => (h l hl k hk).trans (if_pos (by omega))⟩
  · exact fun l _ k _ => by simp

theorem groups_spec (hL : 0 < L.val ∧ L.val ≤ 9) (w n : Usize) (hw : w.val = 4 * L.val) (hn : n.val ≤ 4096) (t : Slice U64) (ht : 4 * L.val * n.val ≤ t.length) (index : U64)
    (hi : index.val < 2 ^ 15) : words.scan_loop0 (L := L) w ⟨0#usize, n⟩ t (.repeat L (.repeat 2#usize 0#u64)) index ⦃ s => ∀ l < L.val, ∀ k < 2,
      cell s l k = if index.val / 4 < n.val ∧ index.val % 2 = k then (t.val[inFours L.val 0 index.val l]!).val else 0 ⦄ := by
  unfold words.scan_loop0
  apply for_spec _ fun i s => ∀ l < L.val, ∀ k < 2, cell s l k = if index.val / 4 < i ∧ index.val % 2 = k then (t.val[inFours L.val 0 index.val l]!).val else 0
  · rintro i _ s hj - e h
    simp only [words.scan_loop0.body, e, bind_tc_ok]
    have le : w.val * i.val + w.val ≤ t.length := le_trans (by rw [hw, ← Nat.mul_add_one]; gcongr; omega) ht
    step as ⟨a, ha⟩
    step as ⟨r, hr, hr'⟩
    step as ⟨g, hg, hg'⟩
    · simp only [hr', ha]; omega
    step with mask_spec as ⟨m, hm⟩
    step as ⟨k, hk⟩
    step with group_spec as ⟨s', hs⟩
    refine ⟨_, rfl, fun l hl q hq => ?_⟩
    have get (x) (hx : x < 4 * L.val) : g.val[x]! = t.val[4 * L.val * i.val + x]! := by
      simp [hg, hr, ha, hw, List.slice, List.getElem?_take_of_lt hx]
    rw [hs l hl q hq, h l hl q hq, hm q (by omega), hm (2 + q) (by omega), get _ (by omega), get _ (by omega)]
    have at' (c) (hc : index.val = 4 * i.val + c) (h4 : c < 4) : inFours L.val 0 index.val l = 4 * L.val * i.val + (4 * l + c) := by
      rw [inFours, show index.val / 4 = i.val by omega, show index.val % 4 = c by omega]; ring
    by_cases c1 : index.val = 4 * i.val + q
    · rw [if_neg (by omega), if_pos c1, if_neg (by omega), if_pos (by omega), at' q c1 (by omega), and_ones]; simp
    by_cases c2 : index.val = 4 * i.val + (2 + q)
    · rw [if_neg (by omega), if_neg c1, if_pos c2, if_pos (by omega), at' _ c2 (by omega), and_ones, Nat.add_assoc]; simp
    · rw [if_neg c1, if_neg c2, Nat.and_zero, Nat.and_zero, Nat.or_zero, Nat.or_zero]; exact if_congr (by omega) rfl rfl
  · rintro s _ e h
    simp only [words.scan_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
  · intro l hl k hk
    interval_cases k <;> simp [cell, nl, hl]

theorem scan_spec (L : Usize) (t : Slice U64) (g : U64) (size : ℕ) (hL : 0 < L.val ∧ L.val ≤ 9) (ht : t.length = L.val * size) (h4 : size % 4 = 0) (hs : size ≤ 16384) (hg : g.val < 2 ^ 15) :
    words.scan L t g ⦃ r => wl r.val = if g.val / 2 < size then words (wl t.val) ((List.range L.val).map (inFours L.val size (g.val / 2))) else .replicate L.val 0 ⦄ := by
  unfold words.scan
  have e4 : t.length = 4 * L.val * (size / 4) := by rw [ht, Nat.mul_comm 4, Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)]
  step as ⟨index, hx⟩
  step as ⟨w, hw⟩
  step as ⟨n, hn⟩
  have en : n.val = size / 4 := by rw [hn, hw, Slice.len_val, e4, Nat.mul_div_cancel_left _ (by omega)]
  have ex : index.val = g.val / 2 := by rw [hx, Nat.shiftRight_eq_div_pow]
  step with groups_spec as ⟨s, hs⟩
  apply spec_mono (array_spec L _ _ _ s (fun l (r : U64) => r.val = cell s l 0 ||| cell s l 1) (by simp) fun l hl => ?_)
  · intro r hr
    have v (l) (hl : l < L.val) : (r.val[l]!).val = if g.val / 2 < size then (t.val[inFours L.val size (g.val / 2) l]!).val else 0 := by
      rw [hr l hl, hs l hl 0 two_pos, hs l hl 1 one_lt_two, ex, en]
      by_cases c : g.val / 2 < size
      · rcases Nat.mod_two_eq_zero_or_one (g.val / 2) with d | d <;> simp [c, d, show g.val / 2 / 4 < size / 4 by omega, inFours]
      · simp [c, show ¬ g.val / 2 / 4 < size / 4 by omega]
    refine List.ext_getElem (by split <;> simp [wl, Small.words]) fun l h1 h2 => BitVec.eq_of_toNat_eq ?_
    have hl : l < L.val := by simpa [wl] using h1
    have := v l hl
    rw [getElem!_pos r.val l (by simpa using hl)] at this
    simp only [wl, List.getElem_map, UScalar.bv_toNat, this]
    split
    · simp only [Small.words, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem!_eq_getElem?_getD]
      cases t.val[inFours L.val size (g.val / 2) l]? <;> rfl
    · simp
  · simp only [words.scan.closure_1.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    step*
    simp [cell, nl, *]

end NistP.Small.Aeneas.Port
