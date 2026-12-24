import CallerProg.Naming
import CallerProg.More
import CallerProg.NamingSpecB
/-! Contracts: heads, and the line of sizes. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

theorem read_head (c : Sizes) : Sizes.read c.head = c := by simp [Sizes.read, Sizes.head]
theorem c_least.spec (h : Vec) (hs : h.size = 4) (bh : Bnd h 256) : c_least.Does O [] [h] fun r _ => r = (Sizes.read h.toList).least := by
  vc_start; vc
  all_goals simp only [Sizes.read, Sizes.least, getD_toList]
  all_goals (split <;> omega)
theorem c_fit.spec (h : Vec) (hs : h.size = 4) (bh : Bnd h 256) : c_fit.Does O [] [h] fun r _ => r = bit (Sizes.read h.toList).Fit := by
  vc_start; vc
  unfold Sizes.Fit
  rw [← h_c_least]
  simp only [Sizes.read, getD_toList]
  exact bit_congr (by omega)
theorem c_numbers.spec (u s : Vec) (hu : u.size = 64) (hs : s.size < 2 ^ 32) (bu : Bnd u 256) (bs : Bnd s 256) : c_numbers.Does O [] [u, s] fun r out =>
    r = (numbers s.toList).length ∧ r ≤ 2 ^ 32 ∧ Bnd (out 0) 256 ∧ ∀ j < r, j < 64 → rd (out 0) j = (numbers s.toList).getD j 0 := by
  vc_start; vc
  vc_for n ≤ i ∧ v ≤ 255 ∧ Bnd u 256 ∧ ∃ l, ((s.toList ++ [0]).take i).foldl scan ([], 0, 0) = (l, v, on) ∧ n = l.length ∧ ∀ j < n, j < 64 → rd u j = l.getD j 0
  · exact ⟨Nat.le_refl _, by omega, bu, [], rfl, rfl, nofun⟩
  · obtain ⟨i1, i2, i3, l, i4, i5, i6⟩ := inv
    have e : (s.toList ++ [0]).take (i + 1) = (s.toList ++ [0]).take i ++ [rd s i] := by
      rw [List.take_add_one]; congr 1
      by_cases k : i < s.size
      · rw [List.getElem?_append_left (by simpa), rd_eq]; simp [k]
      · rw [List.getElem?_append_right (by simp; omega), rd_of_le (by omega)]; simp [show i - s.size = 0 by omega]
    rw [e, List.foldl_append, i4]
    vc
    vc_cut x = rd s i
    · vc
      · exact hx
      · exact (rd_of_le (by omega)).symm
    rw [← hcut]
    vc
    · refine ⟨by omega, by split at hv <;> omega, i3, l, ?_, i5, i6⟩
      simp only [List.foldl, scan, if_pos hc]; congr 2; split at hv <;> omega
    · have k : List.foldl scan (l, v, on) [x] = (l ++ [v], 0, 0) := by simp only [List.foldl, scan, if_neg hc_0, if_pos hc]
      rw [k]
      vc_split
      · vc
        refine ⟨by omega, by omega, i3.wr (by omega), _, rfl, by simp; omega, fun j h1 h2 => ?_⟩
        rw [rd_wr, List.getD_eq_getElem?_getD]; split
        · rw [List.getElem?_append_right (by omega)]; simp [show j - l.length = 0 by omega]
        · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]; exact i6 j (by omega) h2
      · vc
        refine ⟨by omega, by omega, i3, _, rfl, by simp; omega, fun j h1 h2 => ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]; exact i6 j (by omega) h2
    · exact ⟨by omega, i2, i3, l, by simp only [List.foldl, scan, if_neg hc_0, if_neg hc], i5, i6⟩
  · vc
    obtain ⟨i1, i2, i3, l, i4, i5, i6⟩ := inv
    rw [List.take_of_length_le (by simp)] at i4
    unfold numbers
    rw [i4]
    exact ⟨i5, by omega, i3, i6⟩
theorem c_render.spec (n : Nat) (a u : Vec) (ha : a.size = 340) (hu : u.size = 64) (hn : n ≤ 64) (ba : Bnd a 256) (bu : Bnd u 256) :
    c_render.Does O [n] [a, u] fun r out => r ≤ 320 ∧ Bnd (out 0) 256 ∧ (out 0).toList.take r = render (rd u) n := by
  vc_start; vc
  vc_for l ≤ 5 * i ∧ Bnd a 256 ∧ a.toList.take l = render (rd u) i
  · exact ⟨Nat.le_refl _, ba, rfl⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    vc_cut l ≤ 5 * i + 2 ∧ Bnd a 256 ∧ a.toList.take l = render (rd u) i ++ gap i
    · vc_split
      · vc_split
        · vc
          refine ⟨by omega, (i2.wr (by omega)).wr (by omega), ?_⟩
          subst_vars
          rw [take_wr_succ (by simp; omega), take_wr_succ (by omega), i3, gap, if_neg (by omega), if_pos (by omega), List.append_assoc]; rfl
        · vc
          refine ⟨by omega, i2.wr (by omega), ?_⟩
          subst_vars
          rw [take_wr_succ (by omega), i3, gap, if_neg (by omega), if_neg (by omega)]
      · vc
        exact ⟨by omega, i2, by rw [i3, gap, if_pos (by omega), List.append_nil]⟩
    obtain ⟨c1, c2, c3⟩ := hcut
    have := bu i
    vc
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := h_c_dec
    refine ⟨by omega, c2.splice d6, ?_⟩
    rw [toList_splice (by omega), d5, hl, render, ← c3, List.append_assoc, List.append_assoc, ← List.append_assoc, List.take_left' (by simp; omega)]
  · vc
    exact ⟨by omega, inv.2.1, inv.2.2⟩
theorem c_sizes.spec (g s : Vec) (hg : g.size = 64) (hs : s.size < 2 ^ 32) (bg : Bnd g 256) (bs : Bnd s 256) : c_sizes.Does O [] [g, s] fun r out =>
    r ≤ 16 ∧ Bnd (out 0) 256 ∧ (r = 0 → ∀ cs : List Sizes, 1 ≤ cs.length → cs.length ≤ 16 → (∀ c ∈ cs, c.Fit) → s.toList ≠ sizesText cs) ∧
    (r ≠ 0 → ∃ cs : List Sizes, cs.length = r ∧ (∀ c ∈ cs, c.Fit) ∧ s.toList = sizesText cs ∧
      ∀ i < r, (slice (out 0) (4 * i) 4).toList = (cs.getD i ⟨0, 0, 0, 0⟩).head) := by
  vc_start
  vc_step 2
  obtain ⟨n1, n2, n3, n4⟩ := h_c_numbers
  have back : ∀ cs : List Sizes, cs.length ≤ 16 → (∀ c ∈ cs, c.Fit) → s.toList = sizesText cs → n = 4 * cs.length ∧ cs = groups (rd u) cs.length := fun cs h1 h2 h3 => by
    rw [h3, numbers_sizes h2] at n1 n4
    have e : n = 4 * cs.length := by simpa using n1
    refine ⟨e, ?_⟩
    have k : ∀ j < 4 * cs.length, rd u j = flat cs j := fun j hj => by rw [n4 j (by omega) (by omega)]; simp [List.getD_eq_getElem?_getD, hj]
    conv => lhs; rw [← groups_flat cs]
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    rw [k _ (by omega), k (4 * i + 1) (by omega), k (4 * i + 2) (by omega), k (4 * i + 3) (by omega)]
  vc_split
  · vc
    obtain ⟨r1, r2, r3⟩ := h_c_render
    have e : s = slice a 0 l ↔ s.toList = sizesText (groups (rd u) (n / 4)) := by
      rw [vec_eq, ← take_toList, r3, ← render_groups, show 4 * (n / 4) = n by omega]
    let c (j : Nat) : Sizes := ⟨rd u (4 * j), rd u (4 * j + 1), rd u (4 * j + 2), rd u (4 * j + 3)⟩
    vc_for Bnd g 256 ∧ ok = bit (s = slice a 0 l ∧ ∀ j < i, (c j).Fit) ∧ ∀ j < i, (c j).Fit → (slice g (4 * j) 4).toList = (c j).head
    · exact ⟨bg, h_c_equal.trans (bit_congr (by simp)), nofun⟩
    · obtain ⟨i1, i2, i3⟩ := inv
      have := @bit_le (s = slice a 0 l ∧ ∀ j < i, (c j).Fit) _
      vc
      · have b : Bnd (wr (splice g (4 * i) (slice u (4 * i) 4)) (4 * i + 1) (rd u (4 * i + 1) + 192)) 256 := (i1.splice n3.slice).wr (by omega)
        have k : (slice (wr (splice g (4 * i) (slice u (4 * i) 4)) (4 * i + 1) (rd u (4 * i + 1) + 192)) (4 * i) 4).toList = (c i).head := by
          have z : (slice u (4 * i) 4).size = 4 := size_slice (by omega)
          rw [toList_slice_map (by simp; omega)]
          simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, Sizes.head, c]
          rw [rd_wr_ne (by omega), rd_wr_same (by simp; omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_splice_add (by omega) (by omega),
            rd_splice_add (by omega) (by omega), rd_splice_add (by omega) (by omega), rd_slice_lt (by omega), rd_slice_lt (by omega), rd_slice_lt (by omega), Nat.add_comm _ 192]; rfl
        rw [k, read_head] at h_c_fit
        refine ⟨b, ?_, fun j hj f => ?_⟩
        · rw [hok, i2, h_c_fit, band]; exact bit_congr (by rw [forall_lt_succ', and_assoc])
        · by_cases q : j = i
          · exact q ▸ k
          · rw [slice_wr_out (by omega), slice_splice_out (by omega)]; exact i3 j (by omega) f
      · refine ⟨i1.splice n3.slice, (bit_neg fun h => ?_).symm, fun j hj f => ?_⟩
        · have := (h.2 i (by omega)).small; simp only [c] at this; omega
        · by_cases q : j = i
          · have y := f.small; subst q; simp only [c] at y; omega
          · rw [slice_splice_out (by rw [size_slice (by omega)]; omega)]; exact i3 j (by omega) f
    · obtain ⟨i1, i2, i3⟩ := inv
      have := @bit_le (s = slice a 0 l ∧ ∀ j < n / 4, (c j).Fit) _
      vc
      have m : ∀ cs : List Sizes, cs = groups (rd u) (n / 4) → ((∀ x ∈ cs, x.Fit) ↔ ∀ j < n / 4, (c j).Fit) := fun cs q => by
        subst q; simp [groups, c]
      refine ⟨bk, i1, fun h cs h0 h1 h2 h3 => ?_, fun h => ?_⟩
      · obtain ⟨b1, b2⟩ := back cs h1 h2 h3
        have b3 : cs = groups (rd u) (n / 4) := by rw [show n / 4 = cs.length by omega]; exact b2
        rw [bit_pos ⟨e.2 (b3 ▸ h3), (m cs b3).1 h2⟩] at i2
        rw [if_pos i2] at hk; omega
      · have o : ok = 1 := by split at hk <;> omega
        rw [if_pos o] at hk
        obtain ⟨y1, y2⟩ := bit_eq_one.1 (i2 ▸ o)
        refine ⟨groups (rd u) (n / 4), by simp [groups, hk], (m _ rfl).2 y2, e.1 y1, fun j hj => ?_⟩
        rw [i3 j (by omega) (y2 j (by omega))]
        simp [groups, c, List.getD_eq_getElem?_getD, show j < n / 4 by omega]
  · vc
    exact ⟨by omega, bg, fun _ cs h0 h1 h2 h3 => by have := (back cs h1 h2 h3).1; omega, fun h => absurd rfl h⟩
end Threshold.CCode
