import CoordinatorProg.LineRep
/-! Sums of tags, and tags against their hashes. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {c : Lot} {i : Place}
open Seal

theorem xor_spec {x tags : Vec} {g : Nat} (hx : x.size = 64) (ht : tags.size = 64 * g ∧ Bnd tags 256) (hg : g ≤ 256) :
    l_xor.Does O [g] [x, tags] fun _ out => (out 0).toList = tagSum g tags.toList ∧ (out 0).size = 64 ∧ Bnd (out 0) 256 := by
  obtain ⟨st, bt⟩ := ht
  vc_start
  vc
  vc_for Bnd x 256 ∧ x.toList = tagSum u tags.toList
  · exact ⟨Bnd.zeros (by decide), by rw [toList_zeros, hx]; rfl⟩
  · obtain ⟨bK, ik⟩ := inv
    vc_for Bnd x 256 ∧ Fill x x₀ (fun t => rd x₀ t ^^^ rd tags (64 * u + t)) t
    · exact ⟨bK, Fill.start⟩
    · obtain ⟨j1, j2⟩ := inv
      have b3 := xor_lt (j1 t) (bt (64 * u + t))
      vc
      exact ⟨j1.wr b3, j2.wr (by omega) (by rw [j2.here])⟩
    vc
    refine ⟨inv.1, ?_⟩
    rw [tagSum, tab, List.range_succ, List.map_append, List.map_singleton, sumOf_snoc]
    rw [tagSum, tab] at ik
    rw [← ik, (inv.2.is sz_x).toList, toList_eq_map (a := x_1) (n := 64) (by omega), cut, ← toList_slice, toList_slice_map (by omega), xorB,
      List.zipWith_map, List.zipWith_self]
  · vc
    exact ⟨inv.2, by omega, inv.1⟩
theorem fc_snoc {α : Type} {l : List α} {a : α} {Q : Nat → α → Prop} :
    (∀ (u : Nat) j, (l ++ [a])[u]? = some j → Q u j) ↔ (∀ (u : Nat) j, l[u]? = some j → Q u j) ∧ Q l.length a := by
  refine ⟨fun h => ⟨fun u j e => h u j (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e), h _ _ (by simp)⟩, fun h u j e => ?_⟩
  by_cases k : u < l.length
  · exact h.1 u j (by rwa [List.getElem?_append_left k] at e)
  · have := (List.getElem?_eq_some_iff.1 e).1
    obtain rfl : u = l.length := by simp at this; omega
    simp at e; exact e ▸ h.2
theorem fc_cut (a : Bytes) {x n y m : Nat} (h : y + m ≤ n) : cut (cut a x n) y m = cut a (x + y) m := by
  unfold cut
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
theorem fc_others (hs : c.R.places.Pairwise (· < ·)) (hi : i ∈ c.R.places) : (c.R.places.filter (· ≠ i)).length + 1 = c.R.places.length := by
  have := span_count hs hi (a := 0) (n := c.R.places.length) (by omega)
  rwa [span, List.drop_zero, List.take_length, bit_pos ⟨by omega, by have := List.idxOf_lt_length_of_mem hi; omega⟩] at this
/-- hs is the slice of the message a after its tags. -/
theorem meets_spec (T : Tied O o) {hd y tags hs : Vec} {t : Y} {a : Bytes} (f : Fine c) (h : Params c.R i hd) (hy : y.toList = bytesOf t)
    (ht : tags.size = 64 * (c.R.places.length - 1) ∧ Bnd tags 256) (hh : hs.size = 64 * (c.R.places.length - 1) ∧ Bnd hs 256)
    (ha : hs.toList = cut a (64 * (c.R.places.length - 1)) (64 * (c.R.places.length - 1))) :
    l_meets.Does O [] [hd, y, tags, hs] fun r _ => r = bit (Meets o t i (c.R.places.filter (· ≠ i)) tags.toList a) := by
  have gl := fc_others f.sorted h.me
  have srt := f.sorted
  have m128 : c.R.places.length ≤ 128 := by have := Pk.task_eq f.ok.2.1 f.ok.1; omega
  have e : Meets o t i (c.R.places.filter (· ≠ i)) tags.toList a ↔ ∀ (u : Nat) j, (c.R.places.filter (· ≠ i))[u]? = some j →
      (o.ro (.key (cut tags.toList (64 * u) 64) (.thash t j i))).take 64 = cut hs.toList (64 * u) 64 :=
    forall_congr' fun u => forall_congr' fun j => imp_congr_right fun z => by
      have := (List.getElem?_eq_some_iff.1 z).1
      rw [ha, fc_cut a (by omega), show c.R.places.length - 1 = (c.R.places.filter (· ≠ i)).length by omega]
  rw [bit_congr e]
  clear e ha f
  generalize c.R = R at *
  obtain ⟨G, hG⟩ : ∃ G : Nat → List Place, G = fun k => (span R 0 k).filter (· ≠ i) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Nat → Place → Prop, Q = fun u j =>
    (o.ro (.key (cut tags.toList (64 * u) 64) (.thash t j i))).take 64 = cut hs.toList (64 * u) 64 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = R.places.length := ⟨_, rfl⟩
  have eG : R.places.filter (· ≠ i) = G n := by rw [hG, hn]; simp [span]
  have gle : ∀ k, k ≤ n → (G k).length ≤ (G n).length := fun k hk => by rw [hG]; exact Seal.span_len R i 0 hk
  rw [eG] at gl ⊢
  obtain ⟨st, bt⟩ := ht
  obtain ⟨ss, bs⟩ := hh
  have sy := size_y hy
  have sh := h.size
  have bh := h.bnd
  obtain ⟨-, me, -, -, -, -, p7, p8, p10⟩ := h.par
  have l : R.places.length = R.S.length + R.N.length := List.length_append
  obtain ⟨I, hI⟩ : ∃ I, I = i.val := ⟨_, rfl⟩
  vc_start
  vc
  vc_for rd h 0 = 83 ∧ rd h 1 = 0 ∧ rd h 2 = 0 ∧ rd h 4 = I ∧ Bnd h 256 ∧ c = (G (min k n)).length ∧
    ok = bit (∀ (u : Nat) j, (G (min k n))[u]? = some j → Q u j)
  · have g0 : G (min 0 n) = [] := by rw [hG]; simp [span]
    rw [g0]
    exact ⟨by simp [rd_wr], by simp [rd_wr], by simp [rd_wr], by simp [rd_wr, hI, me], ((Bnd.zeros (by decide)).wr (by decide)).wr (bh 2), rfl,
      (bit_pos nofun).symm⟩
  · obtain ⟨i0, i1, i2, i4, bH, ic, ik⟩ := inv
    by_cases lt : k < R.places.length
    · rw [Nat.min_eq_left (by omega)] at ic ik
      have at' : rd hd (16 + k) = (R.places[k]).val := h_0.at lt
      have ix : R.places[k] = i ↔ k = R.places.idxOf i := ⟨fun e => by rw [← e, (places_nodup srt).idxOf_getElem], fun e => by subst e; exact List.getElem_idxOf _⟩
      have sp : span R 0 (k + 1) = span R 0 k ++ [R.places[k]] := by have := Seal.span_succ R (a := 0) (k := k) (by omega); simpa using this
      generalize R.places[k] = J at at' ix sp
      have jl := J.isLt
      vc_split
      · have ne : J ≠ i := fun e => hc.2 (by rw [p10]; exact ix.1 e)
        have g1 : G (k + 1) = G k ++ [J] := by rw [hG]; simp [sp, ne]
        have gc : c + 2 ≤ n := by have := gle (k + 1) (by omega); rw [g1] at this; simp at this; omega
        vc
        have ev : v.toList = (o.ro (.key (cut tags.toList (64 * c_1) 64) (.thash t J i))).take 64 := by
          rw [xof_v, cut, ← toList_slice, ← Tied.take T (c := .key (slice tags (64 * c_1) 64).toList (.thash t J i))
            (octs_of (size_slice (by omega)) bt.slice) rfl (by decide), slice3 (by simp [sz_h]), slice2 (by simp [sz_h]), hy]
          congr 1
          simp [rd_wr, sz_h, input, encKeyed, le2, i0, i1, i2, i4, hI, at']
        rw [Nat.min_eq_left (by omega), g1]
        refine ⟨by simp [rd_wr, i0], by simp [rd_wr, i1], by simp [rd_wr, i2], by simp [rd_wr, i4], bH.wr (by omega), by simp; omega, ?_⟩
        rw [hok, ik, h_same, band]
        refine bit_congr (fc_snoc.trans (and_congr_right fun _ => ?_)).symm
        rw [← ic, hQ]
        dsimp only
        rw [← ev, cut, ← toList_slice]
        exact Array.toList_inj
      · vc
        have g1 : G (k + 1) = G k := by
          have e : J = i := ix.2 (by omega)
          rw [hG]; simp [sp, e]
        rw [Nat.min_eq_left (by omega), g1]
        exact ⟨i0, i1, i2, i4, bH, ic, ik⟩
    · vc_split
      · omega
      · vc
        rw [Nat.min_eq_right (by omega)] at ic ik ⊢
        exact ⟨i0, i1, i2, i4, bH, ic, ik⟩
  · vc
    rw [Nat.min_eq_right (by omega), hQ] at inv
    exact inv.2.2.2.2.2.2.trans bit_inst
end Threshold.JPf.Ln
