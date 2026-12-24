import MoulinProg.SJudgeBa
/-! The tests on a reply after the outputs. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
section
variable {W : Num → Com} {U : Setup} {o : Ops} {P : SP} {rid : Y} {cs : List Common}
/-- The arrays after the calls. -/
theorem outcomeB {p : Plan} {y : Got} {pub sec pub1 hd px sx res kt to : Vec} {v bad ok : Nat} (hp : Pub eng W U P pub sec) (hk : P.rid = some rid)
    (h : Kept3 U o P rid cs pub sec) (a1 : stepPlan U P = some p) (hy : p.Fits y) (nl : ¬ Spec.Leaves U P) (h27 : P.round = 27 → P.hd.kind = .keygen)
    (s1 : pub1.size = pub.size ∧ Bnd pub1 256 ∧ ∀ n, n < 100992 + 147488 → rd pub1 n = rd pub n)
    (hh : ∀ n, n < 544 → rd hd n = rd pub (4384 + n)) (ht : Has hd 544 (bytesOf (thOf o P y)))
    (sz : px.size = pub.size - 100992 ∧ sx.size = sec.size - 67872) {x : Nat} (hx : x = (48 + 64 * rd to 3) * rd to 2)
    (hto : to.size = 4 ∧ rd to 0 + rd to 1 ≤ (U.par P.hd).places.length ∧
      peers U P.hd P.i (P.round + 1) = (span (U.par P.hd) (rd to 0) (rd to 1)).filter (· ≠ P.i) ∧
      rd to 2 = (peers U P.hd P.i (P.round + 1)).length ∧ rd to 2 ≤ 255 ∧ rd to 3 = bit (Spec.Leaves U P))
    (q1 : Hdr (U.par P.hd) P.i (eng.ep (U.par P.hd)) (eng.es (U.par P.hd)) (eng.mx (U.par P.hd)) hd px sx) (q2 : kt.size = 4384 ∧ Bnd kt 256)
    (q3 : P.hd.kind ≠ .keygen → kt = ktOf pub ∧ (P.hd.kind = .batch → ∃ w, W4 px 16416 (1024 * P.hd.K) w))
    (q4 : Tests U P cs y.1 → let nx := Next o U P rid cs y.1 { y.1.x.com with aux := [y.2.2] } (thOf o P y)
      if P.hd.kind = .reshare ∨ (P.hd.kind = .keygen ∧ cs.length = 26) then True
      else if P.hd.kind = .batch ∧ cs.length = (U.par P.hd).k + 8 then Readies o U P rid (thOf o P y) nx px sx
      else Sends o U W P rid (thOf o P y) nx (cs.length + 1) x hd px sx res kt)
    (q5 : Spares hd (sxOf sec) sx)
    (hb : bad = (((badTags o U P cs.length y.1).head?).map (·.val)).getD 256) (hok : ok = bit (Tests U P cs y.1))
    (hv : v = if Received o U P y ∧ OwnOk U P cs.length y.1 then (if bad < 256 then (if P.hd.kind = .batch then 2 + bad else 0) else ok) else 0) :
    Outcome W U o P rid 3 (reply o U P y.1 y.2.1 y.2.2) v pub sec (splice pub1 100992 px) (splice sec 67872 sx) hd kt res to := by
  have A := hp.adm
  have ⟨z1, z2⟩ := hp.size
  have round := h.round.1
  have e1 : pxOf (splice pub1 100992 px) = px := by
    unfold pxOf; rw [size_splice, s1.1]; exact slice_splice_same sz.1 (by omega)
  have e2 : sxOf (splice sec 67872 sx) = sx := by
    unfold sxOf; rw [size_splice]; exact slice_splice_same sz.2 (by omega)
  obtain ⟨v1, v2, v3⟩ := verdict_post hk h.post (holds_ofB A.ok A.me h.keeps.1) a1 hy hb (hok ▸ hv)
  have rep : Reports P 3 ↔ P.hd.kind = .reshare ∨ (P.hd.kind = .keygen ∧ cs.length = 26) := by
    refine ⟨fun a => a.2.imp id fun b => ?_, fun a => ⟨rfl, a.imp id fun b => by omega⟩⟩
    have l := h.post.len
    cases k : P.hd.kind <;> rw [k] at l
    · exact ⟨rfl, by omega⟩
    · have := k_plain (R := U.par P.hd) k
      split at this <;> omega
    · have := h.round.2.1 k; omega
  have qu : Quiet U P 3 ↔ P.hd.kind = .batch ∧ cs.length = (U.par P.hd).k + 8 :=
    ⟨fun a => ⟨a.2.1, by have := a.2.2; omega⟩, fun a => ⟨rfl, a.1, by omega⟩⟩
  refine ⟨⟨size_splice.trans s1.1, size_splice⟩, ⟨s1.2.1.splice q1.bpx, hp.bnd.2.splice q1.bsx⟩,
    ⟨fun n hn => (rd_splice_out (.inl hn)).trans (s1.2.2 n (by omega)), fun n hn => rd_splice_out (.inl hn)⟩, by rw [e1, e2]; exact q1, hh, fun _ => by rw [e2]; exact q5,
    ⟨q2.1, q2.2, fun k => (q3 k).1⟩, hto, v1, fun a => ⟨(v2 a).1, fun b => ⟨(v2 a).2, ?_⟩⟩, fun a b => ?_, fun a b => ?_, fun a b c => ?_⟩
  all_goals clear v1
  · rw [e1]
    exact (q3 (by rw [b.2.1]; decide)).2 b.2.1
  · have g := q4 (v3 a).1
    have b := qu.1 b
    dsimp only at g
    rw [if_neg (fun c => c.elim (fun c => by rw [b.1] at c; cases c) fun c => by rw [b.1] at c; cases c.1), if_pos b] at g
    rw [e1, e2, (v3 a).2]
    exact ⟨_, ht, g⟩
  · have b := rep.1 b
    obtain ⟨k, g1, _, g3⟩ := h.post.key (b.symm)
    refine ⟨k, ?_, g3⟩
    rw [(v3 a).2]
    unfold Next
    dsimp only
    rw [if_pos b, g1]
  · have g := q4 (v3 a).1
    have c := fun x => c (rep.2 x)
    dsimp only at g
    rw [if_neg c, if_neg fun x => b (qu.2 x)] at g
    rw [e1, e2, (v3 a).2]
    exact seals_ofB ⟨round, h.round.2.2⟩ h.keeps nl (fun x => c (.inl x))
      (next_fileB c fun k => by have l := h.post.len; rw [k] at l; exact l) h27
      (fun k a => by have := (hold_facts q1).1.1 a; rw [show (U.par P.hd).kind = P.hd.kind from rfl, k] at this; cases this) ht hx g
end
variable (O : Oracle)

theorem judge_post {o : Ops} (T : Tied O o) (W : Num → Com) (U : Setup) (P : SP) (rid : Y) (p : Plan) (y : Got) (pub sec res to th nm fl inp ix pl : Vec)
    (hp : Pub eng W U P pub sec) (hl : Live U P pub sec) (hk : Keyed U P rid pub sec) {cs : List Common} (h : Kept3 U o P rid cs pub sec)
    (ha : Awaits U P 3 p pl nm fl (hdOf pub)) (hy : Located p y inp ix) (ht : th.toList = bytesOf P.th) (hr : res.size = 4 ∧ to.size = 4) :
    j_judge.Does O [3] [pub, sec, hdOf pub, ktOf pub, res, to, ksOf sec, th, nm, fl, inp, ix, pl] fun v out =>
      Outcome W U o P rid 3 (reply o U P y.1 y.2.1 y.2.2) v pub sec (out 0) (out 1) (out 2) (out 3) (out 4) (out 5) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ha
  rw [if_neg (by decide)] at a8
  obtain ⟨cs', c0, c1, c2, c3, c4, c5, c6⟩ := a8
  obtain rfl : cs = cs' := Option.some.inj (h.post.cs_eq.symm.trans c0)
  have H := hp.hdr
  have A := hp.adm
  have hi := holds_ofB A.ok A.me h.keeps.1
  have ⟨s1, s2⟩ := hp.size
  have ⟨b1, b2⟩ := hp.bnd
  have spx : (pxOf pub).size = pub.size - 100992 := size_slice (by omega)
  have ssx : (sxOf sec).size = sec.size - 67872 := size_slice (by omega)
  have rhd : ∀ n, n < 608 → rd (hdOf pub) n = rd pub (4384 + n) := fun n hn => rd_slice_lt hn
  have hks : (ksOf sec).size = 67872 ∧ Bnd (ksOf sec) 256 := ⟨size_slice (by omega), b2.slice⟩
  have hkt : (ktOf pub).size = 4384 ∧ Bnd (ktOf pub) 256 := ⟨size_slice (by omega), b1.slice⟩
  have round := h.round.1
  have r3 : 7 ≤ P.round ∧ P.round ≤ 28 ∧ (P.round = 27 → P.hd.kind = .keygen) := by
    have l := h.post.len
    have m := h.round.2.1
    cases k : P.hd.kind <;> rw [k] at l
    · exact ⟨by omega, by omega, fun _ => rfl⟩
    · have := k_plain (R := U.par P.hd) k
      split at this <;> exact ⟨by omega, by omega, by omega⟩
    · have := m k
      exact ⟨by omega, by omega, by omega⟩
  have r9 : rd (hdOf pub) 9 = P.round := (rhd 9 (by decide)).trans hl.round
  have sk : Has (ksOf sec) 1256 P.sk := (Has.shift s2 (by rw [(hk.sk (by omega)).2]; decide)).2 (hk.sk (by omega)).1
  have own := own_iffB (sec := sec) h.post hy ((Has.shift (o := 67872) (x := holdAt (hdOf pub)) (by omega) (by have := h.sent.1.1; omega)).1 h.sent.1) (a2.2.1.2.2.2 P.i).1 c5
  have hG : (sendersPost U P cs.length).Pairwise (· < ·) ∧ ∀ j, p.tag j ↔ j ∈ sendersPost U P cs.length := by
    unfold sendersPost
    split
    · next c => exact ⟨.nil, fun j => ⟨fun a => absurd c ((c6 j).1 a).1, nofun⟩⟩
    · next c => exact ⟨(A.sorted.sublist at_subB).filter _, fun j => by rw [c6 j, List.mem_filter]; simp [c]⟩
  have pkG : ∀ j ∈ (P.at U).G, j ≠ P.i → pkAt (ksOf sec) j = P.pk j := fun j hj => hk.pk j (at_subB.subset hj)
  have pkS : ∀ j ∈ sendersPost U P cs.length, pkAt (ksOf sec) j = P.pk j := fun j hj => by
    unfold sendersPost at hj
    split at hj
    · cases hj
    · exact pkG j (List.mem_filter.1 hj).1 (by simpa using (List.mem_filter.1 hj).2)
  have ck := j_checks.spec O T P p y P.th _ _ _ th nm inp ix pl (bit (Spreads U P cs.length)) hks ht ⟨c3, tnOk_post _⟩ a2 hy bit_le hG pkS
  rw [bad_eqB, ← c1] at ck
  have rc := j_receive.spec O T (ksOf sec) (hdOf pub) inp ix pl H.toParams a2 hy hks (listed_ofB A.me hi _) a6 ⟨a7, fun _ => ⟨sk, (hk.sk (by omega)).2⟩⟩
  have rid0 : Has (hdOf pub) 480 (bytesOf rid) := (Has.shift (by omega) (by simp [bytesOf])).2 hk.rid_eq.2
  have me := H.par.2.1
  have kind := H.par.1
  have hout := H.out
  have sh : P.hd.kind = .batch → P.share.Len (2176, 1024) ∧ W8 (ksOf sec) 46368 2176 P.share.sec.p ∧ W4 (ksOf sec) 63776 1024 P.share.sec.q := fun b => by
    have i : P.i ∈ (U.par P.hd).S := by
      have : (P.at U).G = (U.par P.hd).S := if_neg (by rw [b]; decide)
      exact this ▸ hi
    have w := hl.share (by rw [b]; decide) i
    exact ⟨A.share (by rw [b]; decide) i, w8_iff.2 ((w8_iff.1 w.1).slice (u := 0) (by omega) (by decide) (by omega)),
      w4_iff.2 ((w4_iff.1 w.2).slice (u := 0) (by omega) (by decide) (by omega))⟩
  have nl : ¬ Spec.Leaves U P := fun c => c.elim (fun c => by omega) fun c => by
    have : (P.at U).G = (U.par P.hd).S := if_neg (by rw [c.1]; decide)
    exact c.2.2 (this ▸ hi)
  have kk := hp.key
  have post := h.post
  have hsent := h.sent.1
  have hold := hold_spec O H
  have hlt : holdAt (hdOf pub) < 2 ^ 40 := by have := H.eng; unfold holdAt; split <;> omega
  have slt : sec.size < 2 ^ 41 := by have := H.eng; omega
  rw [← me] at own ck
  generalize ehd : hdOf pub = hd at *
  generalize eks : ksOf sec = ks at *
  generalize ekt : ktOf pub = kt at *
  have shd := H.size
  have bhd := H.bnd
  have spl := a2.1.1
  have bpl := a2.2.2.1
  have six := hy.size
  have bi := hy.bnd
  have ⟨sks, bks⟩ := hks
  have ⟨skt, bkt⟩ := hkt
  have ⟨sres, sto⟩ := hr
  have sth : th.size = 64 := by rw [size_of_toList ht]; simp [bytesOf]
  have bl : ∀ n, n < 2 ^ 26 → lenP n < 2 ^ 32 := fun n hn => by unfold lenP; omega
  have bl0 := bl _ (bpl (16 + 2 * rd hd 2))
  have ⟨o1, o2, o3⟩ := own
  have nth := fun room (b : Bnd room 256) => j_nextth.spec O T (p := p) (y := y) P.th hd room th inp ix pl ⟨shd, bhd⟩ ht a2 hy
    ⟨b, fun c => absurd (c4.symm.trans c) (by decide)⟩
  have w0 : Num.le (slice hd 272 8).toList 0 8 = word hd 272 := le_slice_zero (Nat.le_refl _)
  have fin := fun pub1 hd1 px sx res1 kt1 to1 v bad ok => @outcomeB W U o P rid cs p y pub sec pub1 hd1 px sx res1 kt1 to1 v bad ok hp hk.rid_eq.1 h a1 hy.fits nl r3.2.2
  have pst : ∀ (pub1 hd1 res1 : Vec), (pub1.size = pub.size ∧ Bnd pub1 256 ∧ ∀ n, n < 100992 + 147488 → rd pub1 n = rd pub n) →
      (hd1.size = 608 ∧ Bnd hd1 256 ∧ Has hd1 544 (bytesOf (thOf o P y)) ∧ ∀ n, n < 544 → rd hd1 n = rd hd n) → (res1.size = 4 ∧ rd res1 0 ≤ 40000) → _ :=
    fun pub1 hd1 res1 u1 u2 u3 =>
    have u : (pxOf pub1).size = (pxOf pub).size := by rw [spx]; unfold pxOf; rw [u1.1]; exact size_slice (by omega)
    post_spec O T (W := W) (rc := y.2.2) (px := pxOf pub1) (sx := sxOf sec) (kt := kt) (ks := ks)
      ⟨H.movedB ⟨u2.1, u2.2.1⟩ u2.2.2.2 u u1.2.1.slice, hi, ⟨hk.rid_eq.1, rid0.keep (u2.1.trans shd.symm) fun k _ hk => u2.2.2.2 k (by
        simp only [bytesOf, List.length_map, List.length_finRange] at hk; omega)⟩, hks, pkG, sh, skt, bkt, fun k e => ⟨A.task.2.2.2.2.2.2 k e, kk k e⟩⟩
      A.sorted (A.writes h.keeps.1) (post.movedB A.ok u fun n hn => by
        unfold pxOf; rw [rd_slice_lt (by omega), rd_slice_lt (by omega), u1.2.2 _ (by omega)])
      ((u2.2.2.2 9 (by decide)).trans (r9.trans round)) u2.2.2.1 ((hold_same u2.2.2.2).1 ▸ hsent) a1 hy u3
  have tells : ∀ n, n = kindOf (U.par P.hd) → n % 2 ^ 1 ^^^ 1 ≤ 1 ∧ (n % 2 ^ 1 ^^^ 1 = 1 ↔ P.hd.kind = .batch) := fun n e => by
    have k : (U.par P.hd).kind = P.hd.kind := rfl
    rw [e, kindOf, k]
    cases P.hd.kind
    · dsimp only; decide
    · dsimp only; split <;> exact ⟨by decide, by decide⟩
    · dsimp only; decide
  have par := fun hd1 (a : hd1.size = 608 ∧ Bnd hd1 256) (b : ∀ n, n < 544 → rd hd1 n = rd hd n) => (H.movedB a b rfl H.bpx).toParams
  unfold pxOf sxOf at pst
  clear c3 c5 c6 hG pkS sk a3 a4 a6 a7 sh pkG rid0 post kk
  vc_start
  vc_call (j_lenp.spec O)
  vc_step 1
  have el : l = lenP (rd pl (16 + 2 * rd hd 2)) + 3 * rd pl (17 + 2 * rd hd 2) := by rw [hl, h_j_lenp]
  rw [← el] at o1 o2 o3
  clear own
  vc_call hold
  vc_step 1
  have eb : b = 67872 + holdAt hd := by rw [hb, h_j_hold, if_pos rfl]
  rw [← eb] at o1 o3
  vc_call rc
  have br : j_receive_r ≤ 1 := h_j_receive ▸ bit_le
  vc_step 2
  vc_call ck
  vc_step 2
  have eo : 100992 + 147488 ≤ o ∧ o ≤ pub.size := by have := h_load64.1; omega
  have bb : bad ≤ 256 := by
    rw [h_j_checks]
    generalize List.head? _ = z
    cases z with
    | none => exact Nat.le_refl _
    | some j => exact Nat.le_of_lt j.isLt
  have epre : pre = bit (Received o_0 U P y ∧ OwnOk U P cs.length y.1) := by
    rw [hpre, Nat.mod_eq_of_lt (show j_receive_r < 2 ^ 1 by omega), h_j_receive, h_same]
    by_cases q1 : Received o_0 U P y <;> by_cases q2 : OwnOk U P cs.length y.1 <;> simp [bit, q1, q2, o3]
  vc_call (nth _ b1.slice)
  obtain ⟨n1, n2, n3, n4, -, n6⟩ := h_j_nextth
  vc_call (j_peers.spec O U P to _ _ sto (par _ ⟨n1, n2⟩ n4) A.ok A.sorted)
  have e9 : rd hd 9 = P.round := (n4 9 (by decide)).trans r9
  rw [e9] at h_j_peers
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := h_j_peers
  have bx : (48 + 64 * rd to 3) * rd to 2 ≤ 112 * 255 := Nat.mul_le_mul (by omega) t5
  have u1 : (splice pub o pub').size = pub.size ∧ Bnd (splice pub o pub') 256 ∧ ∀ n, n < 100992 + 147488 → rd (splice pub o pub') n = rd pub n :=
    ⟨size_splice, b1.splice n6, fun n hn => rd_splice_out (.inl (by omega))⟩
  have ⟨g1, g2⟩ := tells _ ((n4 1 (by decide)).trans kind)
  generalize splice pub o pub' = pub1 at u1 ⊢
  have ⟨sp1, bp1, _⟩ := u1
  vc_step 2
  vc_split
  · exact absurd hc (by decide)
  have ps := pst pub1 hd (wr res 0 ((48 + 64 * rd to 3) * rd to 2)) u1 ⟨n1, n2, n3, n4⟩ ⟨by simp [sres], by rw [rd_wr_same (by omega)]; omega⟩
  rw [sp1] at ps
  vc_call ps
  obtain ⟨p1, p2, p3, p4, p5, p6, -, p8, p9⟩ := h_j_post
  vc_call (j_verdict.spec O _ _ _ _ ⟨bpre, bb, p5 ▸ bit_le, g1⟩)
  vc
  refine fin pub1 hd _ _ _ _ to _ bad _ u1 (fun n hn => (n4 n hn).trans (rhd n (by omega))) n3 ⟨by omega, by omega⟩ (rd_wr_same (by omega))
    ⟨t1, t2, t3, t4, t5, t6 rfl⟩ p1 ⟨p3, p4⟩ (fun k => ⟨(p6 k).1.trans ekt.symm, (p6 k).2.2.1⟩) p8 p9 h_j_checks p5 ?_
  rw [h_j_verdict, epre]
  simp only [bit_eq_one, g2]
end Threshold.JPf
