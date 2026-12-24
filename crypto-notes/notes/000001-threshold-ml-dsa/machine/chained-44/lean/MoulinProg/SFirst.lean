import MoulinProg.SFirstF
import MoulinProg.SFirstG
import MoulinProg.SFirstH
import MoulinProg.SCases
import MoulinProg.SActs
/-! The entry first. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

theorem j_firste.none (o : Ops) (W : Num → Com) (U : Setup) (pub sec inp msg priv coins : Vec)
    (hr : Rep eng W U o Option.none (pub.toList, sec.toList)) :
    j_firste.Gives O [pub, sec, inp, msg, priv, coins] fun tr => Idle (Rep eng W U o) (pub.toList, sec.toList) tr := by
  have h : pub.toList.headD 0 = 0 := hr.1
  have z : rd pub 0 = 0 := by rw [← getD_toList]; revert h; cases pub.toList <;> exact id
  vc_start
  vc
  · have e : pub.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
    rw [e] at hr ⊢; exact idle_of rfl hr
  · exact idle_of h hr
  all_goals omega
theorem send_encResps (R : Par) (v : View) (key : E2E.Vec) (i : Place) : (R.send v key i []).encResps = [] := by
  unfold Par.send Par.sendR Par.sendP Par.sendKB
  by_cases a : R.kind = .reshare <;> by_cases b : i ∈ R.S <;> by_cases c : R.pk <;> simp [a, b, c, Par.dealMsg]
theorem out_first {R : Par} {v : View} {key : E2E.Vec} {i : Place} {x : List Bytes} :
    outOf (.msg (R.send v key i []) [] x) = encM (R.send v key i [], []) ++ x.flatten := by
  show _ ++ (R.send v key i []).encResps.flatten ++ _ = _
  rw [send_encResps]; simp
theorem first_still {o : Ops} {W : Num → Com} {U : Setup} {P : SP} {pub sec : Vec} (h : State eng W U o P pub sec) (c : rd pub 0 ≠ 1)
    (inp msg : Bytes) : call o U P .first inp msg = still P := by
  have k : ∀ rid, Keyed U P rid pub sec → call o U P .first inp msg = still P := fun rid k => by
    simp only [call, k.rid_eq.1, Option.isSome_some, if_true, ite_self]
  rcases h.1 with h | ⟨_, h | h | h | h⟩
  · exact h.2.2 ..
  · exact absurd h.1 c
  · obtain ⟨_, _, h, _⟩ := h.2.2.2; exact k _ h
  · obtain ⟨_, _, h, _⟩ := h.2.2.2; exact k _ h
  · rcases h.2.2.2 with ⟨_, _, h, _⟩ | h
    · exact k _ h
    · simp only [call, h.1, if_true]
theorem first_killed {o : Ops} {W : Num → Com} {U : Setup} {P : SP} {pub sec : Vec} (h : 0 < pub.size) :
    Acts W (Rep eng W U o) .first (pub.toList, sec.toList) (refuse P)
      [.commit ((wr pub 0 6).toList, (Lang.zeros sec.size).toList), .reply [] []] :=
  acts_of [] List.nil_prefix rfl nofun (show State eng W U o _ (wr pub 0 6) (Lang.zeros sec.size) from
    ⟨.inl ⟨by simpa using h, .inr (rd_wr_same h), over_dead rfl⟩, .ended (.inr (rd_wr_same h)) fun _ => rd_zeros⟩) nofun
    fun pk c => absurd c (not_born (by rw [rd_wr_same h]; decide) pk)

attribute [local irreducible] Par.send encM plain hashesOf call afterFirst encTask in
theorem first_live {op : Ops} (T : Tied O op) (W : Num → Com) (U : Setup) (P : SP) (pub sec inp msg priv coins : Vec)
    (hp : Pub eng W U P pub sec) (h1 : rd pub 0 = 1) (hl : Live U P pub sec) (hu : Unready pub) (hh : Hello U P pub sec) (bi : Bnd inp 256) :
    j_firste.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      Acts W (Rep eng W U op) .first (pub.toList, sec.toList) (call op U P .first inp.toList msg.toList) tr := by
  have a := hp.adm
  have z := hp.size
  have bp := hp.bnd.1
  have bs := hp.bnd.2
  have h256 := places_le a.sorted
  have n1 : (U.par P.hd).places.Nodup := a.sorted.imp fun h => Fin.ne_of_lt h
  have g : Params (U.par P.hd) P.i (slice pub 4384 608) := hp.hdr.toParams
  have gp := g.par
  have pl : (U.par P.hd).places.length = (U.par P.hd).S.length + (U.par P.hd).N.length := List.length_append
  have cl : P.cts.length = (keyPlaces (U.par P.hd) P.i).length := by rw [← hh.cts.1, List.length_map]
  have tl := task_le a.task P.name
  have o1 := hp.hdr.out
  have o2 := hp.hdr.eng
  have sm := eng.small _ trivial a.ok
  have nd : (P.cts.map (·.1)).Nodup := by
    rw [hh.cts.1]; unfold keyPlaces
    have s1 : (U.par P.hd).S.Nodup := n1.sublist (List.sublist_append_left ..)
    split
    · exact .nil
    · exact s1.sublist List.filter_sublist
    · split
      · exact n1.sublist (List.sublist_append_right ..)
      · exact n1.sublist List.filter_sublist
  obtain ⟨F1, F2⟩ := first_call (o := op) (inp := inp.toList) msg.toList hl.alive.1 hh.fresh.1 hh.fresh.2.2.1 a.me n1 nd
  have wd : ∀ x, x + 8 ≤ 608 → word (hdOf pub) x = word pub (4384 + x) := fun x hx => le_slice hx
  have spx : (pxOf pub).size = pub.size - 100992 := size_slice (by omega)
  have ssx : (sxOf sec).size = sec.size - 67872 := size_slice (by omega)
  have bh := g.bnd
  have sh := g.size
  rw [length_toList'] at F1 F2
  vc_start
  vc_step 5
  · omega
  · omega
  vc_call (j_keyed.spec O _ _ size_zeros g a.ok a.sorted)
  obtain ⟨k1, k2, k3, k4⟩ := h_j_keyed
  have r7 : rd (slice pub 4384 608) 7 = rd pub 4391 := rd_slice_lt (by decide)
  have r8 : rd (slice pub 4384 608) 8 = rd pub 4392 := rd_slice_lt (by decide)
  have r10 : rd (slice pub 4384 608) 10 = rd pub 4394 := rd_slice_lt (by decide)
  rw [r10] at k4
  vc_step 2
  have en : n = (U.par P.hd).places.length := by omega
  have ec : c = P.cts.length := by omega
  subst en ec
  vc_step 1
  · rw [F1 (.inl hc)]
    vc
    exact first_killed (by omega)
  vc_step 2
  have etl : tl = (encTask P.hd P.name).length := by
    rw [h_load64.1, le_slice_zero (Nat.le_refl _), ← hp.task.2]; exact rfl
  vc_call (j_ids.spec O T U P.hd P.name P.i P.nonce _ _ _ _ _ g a.sorted ((Has.shift (by omega) (by rw [len_y]; decide)).2 hp.nonce) rfl
    (by rw [etl]; exact hp.task.1.slice) a.task bi (by omega) (by omega))
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := h_j_ids
  vc_step 1
  · rw [F1 (.inr fun x => by have := i1.trans (bit_pos x); omega)]
    vc
    exact first_killed (by omega)
  obtain ⟨t, t1, t2, t3, t4⟩ := F2 (by omega) (Classical.not_not.1 fun x => hc (i1.trans (bit_neg x)))
  rw [t4]
  have H1 := hp.hdr.renewed h256 i2 i3 (fun k hk _ => i4 k (by omega)) ⟨rfl, hp.hdr.bpx⟩ ⟨rfl, hp.hdr.bsx⟩
  have u1 := H1.out
  have u2 := H1.eng
  have w1 : word hd 272 = word pub 4656 := (word_eq fun k hk => i4 _ (by omega)).trans (wd 272 (by decide))
  have w2 : word hd 288 = word pub 4672 := (word_eq fun k hk => i4 _ (by omega)).trans (wd 288 (by decide))
  have v1 : Num.le (slice hd 272 8).toList 0 8 = word hd 272 := le_slice_zero (Nat.le_refl _)
  have v2 : Num.le (slice hd 288 8).toList 0 8 = word hd 288 := le_slice_zero (Nat.le_refl _)
  vc_step 5
  have eo : o = 100992 + word hd 272 := by omega
  have ex : x = word hd 288 := by omega
  have hn : Has hd 416 (bytesOf P.nonce) := hp.nonce.moved (by rw [len_y]; omega) fun k hk => by
    rw [len_y] at hk; rw [i4 _ (by omega), rd_slice_lt (by omega)]; exact congrArg _ (by omega)
  vc_call (rekey_spec O T inp.toList _ _ _ _ _ _ _ a hh (by rfl) z.2 bs z.1 bp H1.toParams rfl i5 i6 ⟨i7, i8⟩ ⟨k1, k2, k3⟩
    ⟨size_slice (by omega), size_slice (by omega), bp.slice, bi.slice⟩
    (fun m y hm => by
      have lm := (List.getElem?_eq_some_iff.1 hm).1
      have c := hh.cts.2 m y hm
      refine (Has.shift (by omega) (by rw [c.1]; omega)).2 ?_
      rw [eo, w1]; exact c.2.2.1)
    (fun m hm => by rw [cut, gotOf, cut, ← toList_slice, ← toList_slice, slice_slice (by omega)]))
  have N := h_j_rekey
  have sk := N.size.1
  vc_step 1
  vc_call (dealt_spec O T (U.par P.hd) P.i (ridOf op U P inp.toList) P.nonce (view (alone (U.par P.hd) P.i).C P.ω P.i (joinOf op U P inp.toList))
    P.share (keyOr P) _ _ _ _ _ a.sorted (by exact H1) (N.keys hp hl i5) hn rfl
    (by exact fun m hm => hh.zero.1 m (by omega)) (by exact fun m hm => hh.zero.2 m (by omega)))
  obtain ⟨s, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := h_j_dealt
  rw [N.binds] at d7 d8
  have q := d3.res
  have q2 := d3.sent.2
  rw [length_body] at q2
  have q3 : rd res 2 < 2 ^ 64 := by rw [q.2.2.1]; unfold lenP at q2; omega
  vc_step 1
  have ez := d7.slice
  rw [← d8, show word hd 288 + 48 = 67920 + x - 67872 by omega] at ez
  have sz : (slice sec' (67920 + x - 67872) l).size = l := size_slice (by omega)
  have bz : Bnd (slice sec' (67920 + x - 67872) l) 256 := d5.slice
  generalize slice sec' (67920 + x - 67872) l = y at ez sz bz ⊢
  have fin : ∀ p : Vec, p.size = pub.size → (Bnd p 256 ∧ rd p 0 = 2 ∧ rd p 4393 = 2 ∧ word p 4688 = rd res 2 ∧ word p 4696 = rd res 3 ∧
      (∀ n, (1 ≤ n ∧ n < 4384) ∨ 4992 ≤ n → rd p n = rd (splice (splice pub 100992 pub') o y) n) ∧
      ∀ n, n < 608 → n ≠ 9 → n < 304 ∨ 320 ≤ n → rd p (4384 + n) = rd hd n) →
      Acts W (Rep eng W U op) .first (pub.toList, sec.toList) (.msg ((U.par P.hd).send (view (alone (U.par P.hd) P.i).C P.ω P.i
        (joinOf op U P inp.toList)) P.share P.i []) [] (hashesOf op U P inp.toList), afterFirst op U P inp.toList t, none)
        [.reveal y.toList, .commit (p.toList, (splice (splice sec 0 ks) 67872 sec').toList), .reply (slice p o l).toList []] := by
    intro p sp ⟨b1, b2, b3, b4, b5, b6, b7⟩
    have er : slice p o l = y := slice_eq (by omega) sz fun j hj => by
      rw [b6 _ (by omega), rd_splice_add (by omega) (by rw [size_splice]; omega)]
    rw [er, ez]
    refine acts_of [_] (by unfold Spec.shown; rw [if_pos (by decide), out_first]; exact List.prefix_refl _) (by rw [out_first]) nofun ?_ nofun
      fun pk c => absurd c (not_born (a := p) (by rw [b2]; decide) pk)
    exact first_state hp hl hu hh ⟨t1, t2, t3⟩ h256 N ⟨i2, fun n hn => (i4 n hn).trans (rd_slice_lt (by omega))⟩ i5 i6 d1 d2 d3 (by omega)
      (d4.trans ssx) ⟨sp, b1, b2, b3, b4, b5⟩
      (fun n hn => by rw [b6 n (by omega), rd_splice_out (by omega), rd_splice_out (by omega)]) b7
      (fun n hn => by rw [b6 _ (by omega), rd_splice_out (by omega), rd_splice_add (by omega) (by omega)])
      ⟨by rw [size_splice, size_splice], (bs.splice N.size.2).splice d5⟩
      (fun n hn => by rw [rd_splice_out (by omega), rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero])
      fun n hn => by rw [rd_splice_add (by omega) (by rw [size_splice]; omega), d6 n hn]
  vc_call (begun_spec O _ _ _ ⟨by rw [size_splice, size_splice]; exact z.1, (bp.splice d1.bpx).splice bz⟩ ⟨i2, i3⟩ ⟨q.1, q3, by omega⟩)
  vc
  exact fin _ (by simpa using sz_pub) h_j_begun

theorem j_firste.some {o : Ops} (T : Tied O o) (W : Num → Com) (U : Setup) (P : SP) (pub sec inp msg priv coins : Vec)
    (h : State eng W U o P pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) :
    j_firste.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      Acts W (Rep eng W U o) .first (pub.toList, sec.toList) (call o U P .first inp.toList msg.toList) tr := by
  by_cases c : rd pub 0 = 1
  · rcases h.1 with h | ⟨hp, h | h | h | h⟩
    · omega
    · exact first_live O T W U P pub sec inp msg priv coins hp c h.2.1 h.2.2.1 h.2.2.2 bi
    all_goals omega
  · rw [first_still h c]
    vc_start
    vc
    · have : 0 < pub.size := h.1.elim (·.1) fun h => Nat.lt_of_lt_of_le (by decide) h.1.size.1
      omega
    · exact acts_still h
    all_goals omega
end Threshold.JPf
