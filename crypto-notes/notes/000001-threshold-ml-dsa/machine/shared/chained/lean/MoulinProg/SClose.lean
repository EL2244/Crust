import MoulinProg.SCloseB
/-! The entries close and handed. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
open Cl

theorem j_closee.some {o : Ops} (T : Tied O o) (W : Num → Com) (U : Setup) (P : SP) (pub sec inp msg priv coins : Vec)
    (h : State eng W U o P pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) :
    j_closee.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      Acts W (Rep eng W U o) .close (pub.toList, sec.toList) (call o U P .close inp.toList msg.toList) tr := by
  vc_start
  vc_step 1
  · vc
    exact stay h (close_still h (.inl (by rw [rd_of_le (by omega)]; decide))) (nil_of hc)
  vc_step 2
  · vc
    exact stay h (close_still h (hc.imp id fun x e => x (by rw [← length_toList', e]; rfl))) rfl
  obtain ⟨p, lv, rid, J, ky, rn⟩ := running h (by omega)
  have ec : call o U P .close inp.toList msg.toList = close o U P rid := by
    rw [← nil_of (pub := inp) (by omega)]; exact call_close lv.alive.1 ky.rid_eq.1 rn.state.1
  have ps := p.size.1
  have ss := p.size.2
  have bp := p.bnd.1
  have bs := p.bnd.2
  vc_step 1
  vc_cut hd = hdOf pub
  · vc; rfl
  have H := p.hdr
  have r9 : rd (hdOf pub) 9 = P.round := (rd_hdOf (by decide)).trans lv.round
  have hr := rn.keys.rid_at
  rw [← hcut] at H r9 hr
  clear hcut
  have hp := H.toParams
  have bd := hp.bnd
  obtain ⟨p1, p2, -, -, -, -, p7, p8, p10⟩ := hp.par
  have kb : kindOf (U.par P.hd) % 2 = 0 ↔ P.hd.kind = .batch := (Pl.kind_iff _).2.2.2.2.1
  have rr := rn.round.1
  vc
  vc_call (j_k.spec O hd hp H.ok)
  vc_step 1
  · vc
    refine stay h (ec.trans (if_pos fun y => ?_)) rfl
    have := kb.2 y.1
    omega
  have ed : close o U P rid = (sealed o P rid true ((U.par P.hd).places.filter (· ≠ P.i)) ((U.par P.hd).places.filter (· ≠ P.i)) ({}, [])
      (P.seeds ++ P.rk.map (·.2)), { P with dead := true }, Option.none) := if_neg (not_not_intro ⟨kb.1 (by omega), by rw [rn.state.2.1]; decide, by omega⟩)
  vc_step 1
  vc_cut ks = ksOf sec
  · vc; rfl
  have bk : Bnd ks 256 := hcut ▸ rn.keys.bnd
  have pk := ky.pk
  have rk := rn.rk
  have sd := rn.seeds
  rw [← hcut] at pk rk sd
  clear hcut
  have w1 : Num.le (slice hd 288 8).toList 0 8 = word hd 288 := le_slice_zero (Nat.le_refl _)
  have w2 : Num.le (slice hd 272 8).toList 0 8 = word hd 272 := le_slice_zero (Nat.le_refl _)
  have e1 := H.eng.2.2
  have e2 := H.out.2
  rw [size_sxOf ss] at e1
  rw [size_pxOf ps] at e2
  have er : (slice hd 480 64).toList = bytesOf rid := by have := hr.slice; rwa [E2E.PF.bytesOf_length] at this
  have lp := Pl.length_places (U.par P.hd)
  have l1 := List.length_pos_of_mem hp.me
  have l2 := ok_places_le H.ok
  vc
  vc_call (j_nseeds.spec O hd hp H.ok)
  vc
  vc_call (j_npartners.spec O hd hp H.ok)
  vc
  vc_for Bnd sec 256 ∧ l = 48 + 64 * c + (rks (U.par P.hd) P.i ks k).length ∧ (rks (U.par P.hd) P.i ks k).length ≤ 64 * k ∧
    Has sec y (List.replicate 48 0 ++ (slice ks 34080 (64 * c)).toList ++ rks (U.par P.hd) P.i ks k)
  · have sc : (slice ks 34080 (64 * c)).size = 64 * c := size_slice (by omega)
    rw [show rks (U.par P.hd) P.i ks 0 = [] from rfl]
    exact ⟨(bs.splice (Bnd.zeros (by decide))).splice bk.slice, hl, Nat.le_refl _, has_start (size_slice (by omega)) (by omega)⟩
  · have hk : k < (U.par P.hd).places.length := by omega
    have ej := hp.at hk
    have sc : (slice ks 34080 (64 * c)).size = 64 * c := size_slice (by omega)
    obtain ⟨i1, i2, i3, i4⟩ := inv
    vc
    · have ne : (U.par P.hd).places[k] ≠ P.i := fun e => by rw [e] at ej; omega
      have sb : (slice ks (17696 + 64 * j) 64).size = 64 := size_slice (by omega)
      have lb : (slice ks (17696 + 64 * j) 64).toList.length = 64 := length_toList'.trans sb
      have lc : (slice ks 34080 (64 * c)).toList.length = 64 * c := length_toList'.trans sc
      rw [rks_next hk ne, ← ej, ← hj, List.length_append, lb, ← List.append_assoc]
      exact ⟨i1.splice bk.slice, by omega, by omega, has_more i4 (by rw [List.length_append, List.length_append, List.length_replicate, lc]; omega) (by omega)⟩
    · rw [rks_same hk (Fin.ext (by omega))]
      exact ⟨i1, i2, by omega, i4⟩
  obtain ⟨i1, i2, i3, i4⟩ := inv
  have tx : List.replicate 48 0 ++ (slice ks 34080 (64 * c)).toList ++ rks (U.par P.hd) P.i ks n = plain ({}, []) (P.seeds ++ P.rk.map (·.2)) := by
    have s : P.seeds = (List.range c).map (seedAt ks) := by
      rw [sd, h_j_nseeds.1]
      by_cases z : P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D
      · rw [if_pos z, if_pos (show (U.par P.hd).kind = .batch ∧ _ from z)]
      · rw [if_neg z, if_neg (show ¬((U.par P.hd).kind = .batch ∧ _) from z)]; rfl
    rw [plain, encM_nil, List.append_nil, List.flatten_append, s, seeds_flat sz_ks c h_j_nseeds.2, rk, List.map_map, h_j_npartners.2, List.append_assoc]
    rfl
  have sc : (slice ks 34080 (64 * c)).size = 64 * c := size_slice (by omega)
  have tl : l = (plain ({}, []) (P.seeds ++ P.rk.map (·.2))).length := by
    rw [← tx, List.length_append, List.length_append, List.length_replicate, show (slice ks 34080 (64 * c)).toList.length = 64 * c from length_toList'.trans sc]
    omega
  rw [tx] at i4
  have lg := length_filter_ne (Pl.nodup_sorted p.adm.sorted) hp.me
  vc
  vc_call (seal_run O (P := P) T (U.par P.hd) rid (P.seeds ++ P.rk.map (·.2)))
  vc
  · obtain ⟨_, s2, s3⟩ := h_j_seal
    have e := s2.slice
    rw [s3] at e
    rw [ec, ed]
    exact kill (rd_wr_same (by rw [size_splice]; omega)) (by rw [size_wr, size_splice]; omega)
      (by rw [e]; unfold Moulin.Spec.shown; rw [if_pos (by simp)]; exact List.prefix_refl _) e rfl nofun
  all_goals first
    | omega
    | exact er
    | exact ⟨(Has.shift (by omega) (by rw [← tl]; omega)).2 (by rw [← Nat.add_assoc, ← hy]; exact i4), by omega⟩
theorem j_closee.none (o : Ops) (W : Num → Com) (U : Setup) (pub sec inp msg priv coins : Vec) (h : Rep eng W U o Option.none (pub.toList, sec.toList)) :
    j_closee.Gives O [pub, sec, inp, msg, priv, coins] fun tr => Idle (Rep eng W U o) (pub.toList, sec.toList) tr := by
  have z : rd pub 0 = 0 := head_rd (pub := pub) h.1
  vc_start
  vc_step 1
  · vc; exact idle h (nil_of hc)
  vc_step 2
  · vc; exact idle h rfl
  · omega
theorem j_handede.some {o : Ops} (T : Tied O o) (W : Num → Com) (U : Setup) (P : SP) (pub sec inp msg priv coins : Vec)
    (h : State eng W U o P pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) :
    j_handede.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      Acts W (Rep eng W U o) .handed (pub.toList, sec.toList) (call o U P .handed inp.toList msg.toList) tr := by
  vc_start
  vc_step 1
  · vc
    exact stay h (handed_still h (by rw [rd_of_le (by omega)]; decide)) (nil_of hc)
  vc_step 2
  · vc
    exact stay h (handed_still h hc) rfl
  obtain ⟨p, lv, ⟨rid, ky⟩, cond⟩ := awake h (by omega)
  have ec := call_handed (o := o) (U := U) (inp := inp.toList) (msg := msg.toList) lv.alive.1
  rw [length_toList'] at ec
  have ps := p.size.1
  have ss := p.size.2
  have bp := p.bnd.1
  have bs := p.bnd.2
  vc_step 1
  vc_cut hd = hdOf pub
  · vc; rfl
  have H := p.hdr
  have r9 : rd (hdOf pub) 9 = P.round := (rd_hdOf (by decide)).trans lv.round
  have ht : Has (hdOf pub) 544 (bytesOf P.th) := (has_hdOf ps (by rw [E2E.PF.bytesOf_length])).2 ky.th
  rw [← hcut] at H r9 ht
  clear hcut
  have hp := H.toParams
  have bd := hp.bnd
  obtain ⟨p1, p2, -, -, -, -, p7, p8, p10⟩ := hp.par
  have kb : kindOf (U.par P.hd) % 2 = 0 ↔ P.hd.kind = .batch := (Pl.kind_iff _).2.2.2.2.1
  vc_cut (P.hd.kind ≠ .reshare → rd to 0 = 0) ∧ rd to 0 + rd to 1 ≤ (U.par P.hd).places.length ∧
      peers U P.hd P.i P.round = (span (U.par P.hd) (rd to 0) (rd to 1)).filter (· ≠ P.i) ∧ rd to 2 = (peers U P.hd P.i P.round).length ∧ rd to 2 ≤ 255
  · vc_call (peers_run O U P _ hd _ size_zeros hp H.ok p.adm.sorted)
    vc
    rw [r9] at h_j_peers
    exact ⟨h_j_peers.1, h_j_peers.2.2.1, h_j_peers.2.2.2.1, h_j_peers.2.2.2.2.1, h_j_peers.2.2.2.2.2.1⟩
  obtain ⟨t0, t1, tG, t2, t3⟩ := hcut
  vc_step 1
  · vc
    refine stay h (ec.trans ?_) rfl
    split
    · exact if_pos fun y => by have := kb.2 y.1; omega
    · rfl
  have b : P.hd.kind = .batch := kb.1 (by omega)
  rw [t0 (by rw [b]; nofun)] at t1 tG
  obtain ⟨q, hq⟩ : ∃ q : Place → Bool, q = fun j => decide (cut inp.toList (48 * (peers U P.hd P.i P.round).idxOf j) 48 ≠
    derive o (P.pk j) (.vtag j P.i P.th false)) := ⟨_, rfl⟩
  have ed : call o U P .handed inp.toList msg.toList = refuse P ((peers U P.hd P.i P.round).find? q) := by
    rw [ec, if_pos (by omega), hq]; exact if_neg (not_not_intro ⟨b, by omega, cond b⟩)
  have l2 := ok_places_le H.ok
  have nd := Pl.nodup_sorted p.adm.sorted
  have eth : (slice hd 544 64).toList = bytesOf P.th := by have := ht.slice; rwa [E2E.PF.bytesOf_length] at this
  vc
  vc_for Bnd t 256 ∧ c = ((span (U.par P.hd) 0 (min k (rd to 1))).filter (· ≠ P.i)).length ∧
    bad = firstOf q ((span (U.par P.hd) 0 (min k (rd to 1))).filter (· ≠ P.i)) ∧ bad ≤ 256
  · exact ⟨Bnd.zeros (by decide), rfl, rfl, by omega⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    vc_split
    · have hk : k < (U.par P.hd).places.length := by omega
      have ej := hp.at hk
      rw [Nat.min_eq_left (by omega)] at i2 i3
      rw [show min (k + 1) (rd to 1) = k + 1 by omega, others_succ hk]
      vc_step 1
      vc_split
      · have ne : (U.par P.hd).places[k] ≠ P.i := fun e => by rw [e] at ej; omega
        have ix := idx_next (n := rd to 1) nd hk (by omega) ne
        rw [← tG, ← i2] at ix
        have ek : (slice sec (1312 + 64 * j) 64).toList = P.pk (U.par P.hd).places[k] := by
          rw [← ky.pk _ (List.getElem_mem hk) ne, pkAt, ← ej, ← hj, cut, ← toList_slice, ksOf, slice_slice (by omega), Nat.zero_add]
        vc_call (Seal.vtag_run O T P.th (U.par P.hd).places[k] P.i false t (slice sec (1312 + 64 * j) 64) (slice hd 544 64) j (rd hd 2) 0
          (hj.trans ej) p2 rfl sz_t (size_slice (by omega)) bs.slice eth)
        have bt := h_j_vtag.2
        have qe : q (U.par P.hd).places[k] = true ↔ ¬ t = slice inp (48 * c) 48 := by
          rw [hq, decide_eq_true_eq, ix.1, ← ek, ← h_j_vtag.1, cut, ← toList_slice, ne_eq, Array.toList_inj]
          exact not_congr eq_comm
        have jl := (U.par P.hd).places[k].isLt
        vc
        · rw [if_neg ne, List.length_append, firstOf_snoc, ← i3, ← i2, ← ej, ← hj]
          refine ⟨bt, by simp only [List.length_cons, List.length_nil]; omega, ?_⟩
          clear ed hq ec tG ix ek i2 i3 cond
          grind [bit]
        all_goals first | omega | grind [bit]
      · vc
        rw [if_pos (Fin.ext (by omega)), List.append_nil]
        exact ⟨i1, i2, i3, i4⟩
    · vc
      rw [show min (k + 1) (rd to 1) = min k (rd to 1) by omega]
      exact ⟨i1, i2, i3, i4⟩
  obtain ⟨i1, i2, i3, i4⟩ := inv
  rw [Nat.min_eq_right (by omega), ← tG] at i3
  rw [ed]
  unfold firstOf at i3
  cases e : (peers U P.hd P.i P.round).find? q with
  | none =>
    rw [e] at i3
    obtain rfl : bad = 256 := i3
    vc
    all_goals first | exact kill (a := .quiet) (rd_wr_same (by omega)) (by rw [size_wr]; omega) (List.prefix_refl _) rfl rfl nofun | omega | simp_all
  | some j =>
    rw [e] at i3
    obtain rfl : bad = j.val := i3
    have jl := j.isLt
    rw [show Moulin.Spec.refuse P (Option.some j) = (.complaint j, { P with dead := true }, Option.none) by simp only [Moulin.Spec.refuse, if_pos b]]
    vc
    · rw [if_pos jl, Nat.add_sub_cancel_left]
      exact kill (rd_wr_same (by omega)) (by rw [size_wr]; omega) (List.prefix_refl _) (toList_of_rd rfl fun i hi => by
        rw [show i = 0 by simp only [size_wr, size_zeros] at hi; omega]; rfl) rfl nofun
    all_goals first | omega | grind
theorem j_handede.none (o : Ops) (W : Num → Com) (U : Setup) (pub sec inp msg priv coins : Vec) (h : Rep eng W U o Option.none (pub.toList, sec.toList)) :
    j_handede.Gives O [pub, sec, inp, msg, priv, coins] fun tr => Idle (Rep eng W U o) (pub.toList, sec.toList) tr := by
  have z : rd pub 0 = 0 := head_rd (pub := pub) h.1
  vc_start
  vc_step 1
  · vc; exact idle h (nil_of hc)
  vc_step 2
  · vc; exact idle h rfl
  · omega
end Threshold.JPf
