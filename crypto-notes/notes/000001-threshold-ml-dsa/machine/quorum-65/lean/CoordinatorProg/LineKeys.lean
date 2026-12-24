import CoordinatorProg.LineY
/-! The disclosed keys in their places. -/
namespace Threshold.JPf.Ln
open E2E hiding Vec Head PartySlot
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Moulin.Out.L Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {op : Ops} {lot : Lot} {B : Ledger} {i : Place}

theorem keys_spec {ks hd t : Vec} {n : Nat} (f : Fine lot) (h : Params lot.R i hd) (hz : ks = Lang.zeros 75048) (hn : n ≤ 64)
    (ht : t.size = 64 * (n + (lot.R.places.length - 1)) ∧ Bnd t 256) : l_keys.Does O [n] [ks, hd, t] fun _ out => Bnd (out 0) 256 ∧
      (∀ s, s < n → seedAt (out 0) s = cut t.toList (64 * s) 64) ∧ (∀ k, k < 17704 ∨ 38184 ≤ k → rd (out 0) k = 0) ∧
      ∀ (u : Nat) j, (lot.R.places.filter (· ≠ i))[u]? = some j → rkAt (out 0) j = cut t.toList (64 * (n + u)) 64 := by
  have gl := fc_others f.sorted h.me
  obtain ⟨m128, l, -, -, nd, -⟩ := f.nums
  clear f
  generalize lot.R = R at *
  obtain ⟨G, hG⟩ : ∃ G : Nat → List Place, G = fun k => (span R 0 k).filter (· ≠ i) := ⟨_, rfl⟩
  have eG : R.places.filter (· ≠ i) = G R.places.length := by rw [hG]; simp [span]
  have gle : ∀ k, k ≤ R.places.length → (G k).length ≤ (G R.places.length).length := fun k hk => by rw [hG]; exact Seal.span_len R i 0 hk
  have gn : ∀ k, (G k).Nodup := fun k => by rw [hG]; exact nd.sublist (List.filter_sublist.trans ((List.take_sublist ..).trans (List.drop_sublist ..)))
  rw [eG] at gl ⊢
  obtain ⟨st, bt⟩ := ht
  have sh := h.size
  have bh := h.bnd
  obtain ⟨-, -, -, -, -, -, p7, p8, p10⟩ := h.par
  subst hz
  vc_start
  vc
  vc_for Bnd ks 256 ∧ y = 64 * (n + (G k).length) ∧ (∀ x, x < 17704 ∨ 34088 ≤ x → rd ks x = rd ks₀ x) ∧
    ∀ (u : Nat) j, (G k)[u]? = some j → rkAt ks j = cut t.toList (64 * (n + u)) 64
  · have g0 : G 0 = [] := by rw [hG]; simp [span]
    rw [g0]
    exact ⟨(Bnd.zeros (by decide)).splice bt.slice, hy, fun _ _ => rfl, nofun⟩
  · obtain ⟨bk, iy, fr, ik⟩ := inv
    have lt : k < R.places.length := by omega
    have at' : rd hd (16 + k) = (R.places[k]).val := h.at lt
    have ix : R.places[k] = i ↔ k = R.places.idxOf i := ⟨fun e => by rw [← e, nd.idxOf_getElem], fun e => by subst e; exact List.getElem_idxOf _⟩
    have sp : span R 0 (k + 1) = span R 0 k ++ [R.places[k]] := by have := Seal.span_succ R (a := 0) (k := k) (by omega); simpa using this
    generalize R.places[k] = J at at' ix sp
    have jl := J.isLt
    have sk : ks.size = 75048 := by simpa using sz_ks
    vc_split
    · have ne : J ≠ i := fun e => hc (by rw [p10]; exact ix.1 e)
      have g1 : G (k + 1) = G k ++ [J] := by rw [hG]; simp [sp, ne]
      have gc : (G k).length + 2 ≤ R.places.length := by have := gle (k + 1) (by omega); rw [g1] at this; simp at this; omega
      have n1 := gn (k + 1)
      subst iy
      have s64 : (slice t (64 * (n + (G k).length)) 64).size = 64 := size_slice (by omega)
      vc
      rw [g1, at'] at *
      refine ⟨bk.splice bt.slice, by rw [List.length_append, List.length_singleton]; omega, fun x hx => by rw [rd_splice_out (by omega), fr x hx],
        fc_snoc.2 ⟨fun u j e => ?_, ?_⟩⟩
      · have : j.val ≠ J.val := fun z => (List.nodup_append.1 n1).2.2 j (List.mem_of_getElem? e) J (.head _) (Fin.ext z)
        rw [← ik u j e]
        exact Keyed.cut_keep size_splice fun x _ _ => rd_splice_out (by omega)
      · rw [rkAt, cut, ← toList_slice, slice_splice_same s64 (by omega), toList_slice]; rfl
    · vc
      have g1 : G (k + 1) = G k := by
        have e : J = i := ix.2 (by omega)
        rw [hG]; simp [sp, e]
      rw [g1]
      exact ⟨bk, iy, fr, ik⟩
  · vc
    obtain ⟨bk, -, fr, ik⟩ := inv
    have sk : ks.size = 75048 := by simpa using sz_ks
    have sn : (slice t 0 (64 * n)).size = 64 * n := size_slice (by omega)
    refine ⟨bk, fun s hs => cut_keep (by omega) (by omega) fun x hx => ?_, fun x hx => by rw [fr x (by omega), rd_splice_out (by omega), rd_zeros],
      by rw [l, ← p7, ← p8]; exact ik⟩
    rw [fr _ (by omega), rd_splice_in (by omega) (by omega) (by rw [size_zeros]; omega), rd_slice_lt (by omega),
      show 0 + (34088 + 64 * s + x - 34088) = 64 * s + x by omega]
theorem keys_zero {α : Type} {a : α} (n k : Nat) : (List.replicate n a).getD k a = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
/-- The replay that these keys open. -/
theorem keys_open {ks hd : Vec} {t : Bytes} (f : Fine lot) (sk : ks.size = 75048 ∧ Bnd ks 256) (hr : Has hd 480 (bytesOf B.rid))
    (h1 : ∀ s, s < lot.seedNo i → seedAt ks s = cut t (64 + 64 * s) 64) (h2 : ∀ k, k < 17704 ∨ 38184 ≤ k → rd ks k = 0)
    (h3 : ∀ (u : Nat) j, (lot.R.places.filter (· ≠ i))[u]? = some j → rkAt ks j = cut t (64 + 64 * (lot.seedNo i + u)) 64) (Y : Rerun)
    (e : Y = ⟨i, tab (lot.seedNo i) fun s => cut t (64 + 64 * s) 64,
      (lot.R.places.filter (· ≠ i)).zipIdx.map fun j => (j.1, cut t (64 + 64 * (lot.seedNo i + j.2)) 64), zeroOm, []⟩) :
    Y.seeds = tab (lot.seedNo i) (seedAt ks) ∧ Keys op lot.R i B.rid (Y.view op lot B).s zeroKey hd ks ∧
      L.bindsOf op lot B i Y.seeds Y.rk = (JPf.bindsOf op lot.R i B.rid (lot.nonce B i) ks).flatten := by
  have p : partners lot.R i = lot.R.places.filter (· ≠ i) := by rw [partners, if_pos (.inr f.ok.2.1)]
  have a : Y.seeds = tab (lot.seedNo i) (seedAt ks) := by rw [e]; exact tab_same fun s hs => (h1 s hs).symm
  have b : Y.rk = (partners lot.R i).map fun j => (j, rkAt ks j) := by
    rw [e, p]
    refine List.ext_getElem (by simp) fun u l1 l2 => ?_
    rw [List.length_map] at l2
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, h3 u _ (List.getElem?_eq_getElem l2)]
  refine ⟨a, ?_, ?_⟩
  · have K := keys_fetch (o := op) (R := lot.R) (i := i) (pk := fun _ => Out.zeros 64) (rk := rkAt ks) (ω := zeroOm) (key := zeroKey) sk hr (fun _ _ => rfl)
      (fun j _ _ => by
        have := j.isLt
        rw [pkAt, cut, ← toList_slice]
        exact toList_of_rd (by rw [size_slice (by omega)]; simp [Out.zeros]) fun x hx => by
          rw [size_slice (by omega)] at hx
          rw [rd_slice_lt hx, h2 _ (by omega)]; exact (keys_zero 64 x).symm)
      fun _ _ => ⟨⟨List.length_replicate, List.length_replicate⟩,
        Wd.congr (p := Fields.P) (Wd.zeros (fun k _ _ => h2 k (by omega)) (by omega)) fun k _ => (keys_zero _ k).symm,
        Wd.congr (p := Fields.q) (Wd.zeros (fun k _ _ => h2 k (by omega)) (by omega)) fun k _ => (keys_zero _ k).symm⟩
    rw [← b] at K
    subst e
    exact K
  · rw [L.bindsOf, JPf.bindsOf, a, b, if_pos (show lot.R.kind = .batch from f.ok.2.1.1), List.map_map, nSeeds, (y_seeds f).1]
    congr 2
    apply List.ext_getElem <;> simp [tab]
attribute [local irreducible] JPf.bindsOf in
theorem bound_spec (T : Tied O op) {sx ks hd a : Vec} (f : Fine lot) (h : Params lot.R i hd) (sk : ks.size = 75048 ∧ Bnd ks 256) (hr : Has hd 480 (bytesOf B.rid))
    (hn : Has hd 416 (bytesOf (lot.nonce B i))) (bs : Bnd sx 256) (hx : word hd 288 + 65536 ≤ sx.size ∧ sx.size < 2 ^ 40)
    (sa : a.size = 192 * (lot.seedNo i + (lot.R.places.length - 1)) ∧ Bnd a 256) : l_bound.Does O [] [sx, ks, hd, a] fun r out => Bnd (out 0) 256 ∧
      (∀ k, k < word hd 288 → rd (out 0) k = rd sx k) ∧ r = bit (a.toList = (JPf.bindsOf op lot.R i B.rid (lot.nonce B i) ks).flatten) := by
  have gl := fc_others f.sorted h.me
  have D := j_binds.spec O T lot.R i B.rid _ sx ks hd (word hd 288) h f.ok.1 f.sorted sk hr hn bs hx
  have lb : (JPf.bindsOf op lot.R i B.rid (lot.nonce B i) ks).flatten.length = a.size := by
    rw [JPf.bindsOf, List.flatten_append, List.length_append, flat_len, flat_len, if_pos (show lot.R.kind = .batch from f.ok.2.1.1), nSeeds, (y_seeds f).1,
      List.length_range, show (partners lot.R i).length = lot.R.places.length - 1 from Nat.succ.inj (by rw [partners, if_pos (.inr f.ok.2.1)]; exact gl.trans (by omega))]
    omega
  generalize (JPf.bindsOf op lot.R i B.rid (lot.nonce B i) ks).flatten = bl at *
  have sh := h.size
  have s1 := sk.1
  vc_start
  vc_call (y_load O (by omega) h.bnd)
  subst h_load64
  vc_call D
  obtain ⟨-, d2, -, d4, d5, d6⟩ := h_j_binds
  have e := d5.slice
  rw [lb, sa.1] at e
  vc_call (same.spec O _ a ((size_slice (by omega)).trans sa.1.symm) d4.slice sa.2)
  vc
  exact ⟨d4, d6, h_same.trans (bit_congr ⟨fun x => x ▸ e, fun x => Array.toList_inj.1 (e.trans x.symm)⟩)⟩
end Threshold.JPf.Ln
