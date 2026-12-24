import MoulinProg.SJudgeA3
import MoulinProg.SAwait
/-! The tests on a reply in a run before its outputs, statement by statement. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

theorem same_bit {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) : bit p = bit q := bit_congr h
theorem judge_core {op : Ops} (T : Tied O op) (W : Num → Com) (U : Setup) (P : SP) (rid : Y) (p : Plan) (y : Got)
    (pub sec hd kt res to ks th nm fl inp ix pl : Vec) (e1 : hd = hdOf pub) (e2 : kt = ktOf pub) (e3 : ks = ksOf sec)
    (hp : Pub eng W U P pub sec) (hv0 : Live U P pub sec) (hk : Keyed U P rid pub sec) {J : Join} (h : Running eng U op P rid J pub sec)
    (ha : Awaits U P 2 p pl nm fl hd) (hy : Located p y inp ix) (ht : th.toList = bytesOf P.th) (hr : res.size = 4 ∧ to.size = 4) :
    j_judge.Does O [2] [pub, sec, hd, kt, res, to, ks, th, nm, fl, inp, ix, pl] fun v out =>
      Outcome W U op P rid 2 (reply op U P y.1 y.2.1 y.2.2) v pub sec (out 0) (out 1) (out 2) (out 3) (out 4) (out 5) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := ha
  rw [if_pos rfl] at a8
  obtain ⟨f0, fn, ft, f1⟩ := a8
  have adm := hp.adm
  have rd2 := h.round
  have pe : p = runPlan (U.par P.hd) P.i (P.t.tr P.i).length (RO.listed U P.hd P.round).length := by
    unfold stepPlan at a1
    rw [hk.rid_eq.1, h.state.1] at a1
    dsimp only at a1
    rw [if_neg fun c => c.elim (fun d => by rw [h.state.2.1] at d; cases d) fun d => by omega] at a1
    exact (Option.some.inj a1).symm
  subst pe
  obtain ⟨vs, c0, c1⟩ := run_cases op U P rid J y adm.ok adm.me hk.rid_eq.1 h.state.1 h.state.2.2.2.2.2.1 h.state.2.1
    ⟨h.state.2.2.1, h.state.2.2.2.1, h.state.2.2.2.2.1⟩ rd2.2 h.om hy.fits
  obtain ⟨t, c2⟩ := Classical.skolem.1 (show ∀ _ : Unit, ∃ t : RunSt, _ from fun _ =>
    (Classical.em (Received op U P y ∧ (U.par P.hd).Form P.i (P.t.tr P.i).length (innerOf op U P rid y) ∧ OwnRun U P J y ∧ badRun op U P y = [] ∧
      (U.par P.hd).test ((P.t.tr P.i).map (·.com)) (innerOf op U P rid y).com)).elim
      (fun a => ((c1 a.1 a.2.1 a.2.2.1).2.2 a.2.2.2.1 a.2.2.2.2).imp fun _ b => Or.inl b) fun a => ⟨P.t, Or.inr a⟩)
  replace c2 := c2 ()
  generalize t () = t at c2
  have hdr := hp.hdr
  rw [← e1] at hdr
  have par := hdr.toParams
  have s1 := hp.size.1
  have s2 := hp.size.2
  have bp := hp.bnd.1
  have bs := hp.bnd.2
  have zh := par.size
  have bh := par.bnd
  have zk : kt.size = 8736 := e2 ▸ size_ktOf s1
  have zs : ks.size = 85672 := e3 ▸ size_ksOf s2
  have bk : Bnd ks 256 := e3 ▸ bs.slice
  have bt : Bnd kt 256 := e2 ▸ bp.slice
  have zt : th.size = 64 := by rw [← length_toList', ht]; simp [bytesOf]
  have zi := hy.size
  have bi := hy.bnd
  have zp := a2.1.1
  have bl := a2.2.2.1
  have h2 : rd hd 2 = P.i.val := par.par.2.1
  have h9 : rd hd 9 = P.round := by rw [e1, rd_hdOf (by decide)]; exact hv0.round
  have wo := hdr.out
  have we := hdr.eng
  rw [size_pxOf s1] at wo
  rw [size_sxOf s2] at we
  have en := (a2.2.1.2.2.2 P.i).1
  have el := (hy.fits.2.2.2.2.1 P.i).1
  have es := ent_small (R := U.par P.hd) (i := P.i) (r := (P.t.tr P.i).length) (rc := (RO.listed U P.hd P.round).length) P.i
  have hv := (hy.parts P.i).1
  rw [← en] at el es
  have lb : lenP (rd pl (16 + 2 * rd hd 2)) + 3 * rd pl (17 + 2 * rd hd 2) = (body (y.1.x.com.ents P.i)).length := by
    rw [length_body, el.1, el.2, h2]
  have ls : lenP (rd pl (16 + 2 * rd hd 2)) + 3 * rd pl (17 + 2 * rd hd 2) ≤ 530 := by
    rw [h2, lenP]; dsimp only at es; omega
  have li : rd ix (8 + rd hd 2) + (lenP (rd pl (16 + 2 * rd hd 2)) + 3 * rd pl (17 + 2 * rd hd 2)) ≤ inp.size := by
    rw [lb, h2]; exact hv.body.1
  have sm := hy.small
  have own := own_iff (U := U) (P := P) (J := J) (a := word hd 304) (b := word hd 312) (sec := sec) hy.fits hv rfl
    ⟨(has_sxOf s2).1 h.sent.1, by rw [e1, word_hdOf (by decide)]; exact h.sent.2.2.1, by rw [e1, word_hdOf (by decide)]; exact h.sent.2.2.2⟩
  have pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → pkAt ks j = P.pk j := e3 ▸ hk.pk
  have sn := senders_facts (U := U) (P := P) adm.sorted
  have k1 := j_receive.spec O T ks hd inp ix pl par a2 hy ⟨zs, bk⟩ (me_listed adm.me rd2) a6
    ⟨a7, fun c => by rw [e3, has_ksOf s2 (by rw [(hk.sk (by omega)).2]; decide)]; exact hk.sk (by omega)⟩
  have k2 : ∀ a b, a = P.i.val → b = 0 → j_checks.Does O [a, b] [ks, th, nm, inp, ix, pl] fun r _ => r = firstBad (badRun op U P y) := by
    rintro _ _ rfl rfl
    by_cases c : sendersOf U P = []
    · refine (checks_none O _ _ _ _ _ _ _ _ zs zt zi a2 fun j g => by rw [ft, c] at g; cases g).mono fun r _ g => g.trans ?_
      rw [badRun, c]; rfl
    · exact j_checks.spec O T P _ y P.th (nameOf U P) (sendersOf U P) ks th nm inp ix pl 0 ⟨zs, bk⟩ ht (fn c) a2 hy (by decide) ⟨sn.1, ft⟩
        fun j g => pk j (sn.2 j g).1 (sn.2 j g).2
  have k3 := word_call O hd 272 (by omega) bh
  have k4 := fun a n (g1 : a = 108800 + word hd 272) (g2 : n = pub.size - a) =>
    j_nextth.spec O T P.th hd (slice pub a n) th inp ix pl ⟨zh, bh⟩ ht a2 hy ⟨bp.slice, fun g => by
      have g := of_decide_eq_true g
      have := (eng.small _ trivial adm.ok).2.2.2 g.2.2
      rw [size_slice (by omega)]
      show lenP ((U.par P.hd).sumLen (P.t.tr P.i).length).1 ≤ _
      rw [g.1]; omega⟩
  have hlt : holdAt hd < 2 ^ 40 := by unfold holdAt; split <;> omega
  vc_start
  vc_call (fun n g => j_lenp.spec O n g)
  vc_step
  vc_call (hold_spec O hdr)
  vc_step
  have eb : b = 85672 := hb
  subst eb
  vc_call k1
  vc_step 2
  vc_call k2
  vc_call k3
  vc_step
  vc_call k4
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h_j_nextth
  have og : 108800 ≤ o := by omega
  have hdr' : Hdr _ _ _ _ _ hd (pxOf (splice pub o pub')) (sxOf sec) := hdr.keep ⟨n1, n2⟩ (fun k _ g _ _ _ => n4 k (by omega))
    ⟨by rw [size_pxOf s1, size_pxOf (by rw [size_splice]; exact s1), size_splice], (bp.splice n6).slice⟩ ⟨rfl, hdr.bsx⟩
  have h9' : rd hd 9 = P.round := (n4 9 (by decide)).trans h9
  have h1' : rd hd 1 = kindOf (U.par P.hd) := hdr'.par.1
  have k5 := fun n (g : n = P.round + 1) => j_peers.spec O U P to hd n hr.2 hdr'.toParams adm.ok adm.sorted
  vc_call k5
  rw [h9'] at h_j_peers
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h_j_peers
  replace p6 := p6 rfl
  have x4 : (64 + 64 * rd to 3) * rd to 2 ≤ 40000 := Nat.le_trans (Nat.mul_le_mul (show _ ≤ 128 by omega) p5) (by decide)
  vc_step 2
  vc_split
  rotate_left
  · first | exact absurd rfl hc | omega | cases hc
  have k6 := j_passes.spec O (U := U) (P := P) hd to 2 hdr'.toParams adm.ok ⟨h9', by omega⟩ ⟨p1, p6⟩
  vc_call k6
  have r0 : rd (wr res 0 ((64 + 64 * rd to 3) * rd to 2)) 0 = (64 + 64 * rd to 3) * rd to 2 := rd_wr_same (by omega)
  have keys : Keys op (U.par P.hd) P.i rid (viewOf op U P rid J y).s P.share hd ks := by
    rw [vs, e3]
    refine (e1 ▸ h.keys).keep ⟨n1.trans zh.symm, fun k _ g => n4 k g⟩ ⟨size_ksOf s2, bs.slice⟩ fun _ _ => rfl
  have k7 := fun px sx rs (g1 : px = pxOf (splice pub o pub')) (g2 : sx = sxOf sec) (g3 : rs = wr res 0 ((64 + 64 * rd to 3) * rd to 2)) =>
    run_spec O T t px sx rs hd ks kt inp ix passes adm hk.rid_eq.1 (g1 ▸ g2 ▸ hdr') keys
      (by
        rw [g1, g2, vs]
        refine eng.frame _ _ _ _ _ _ _ _ _ _ _ _ hdr h.st (by rw [size_pxOf s1, size_pxOf (by rw [size_splice]; exact s1), size_splice]) rfl (fun n g => ?_) fun _ _ _ => rfl
        rw [rd_pxOf, rd_pxOf, rd_splice_out (.inl (by omega))])
      ⟨rd2.2, h9'.trans rd2.1⟩ hy (by rw [g3, r0]; exact ⟨size_wr.trans hr.1, x4⟩) ⟨zk, bt, e2 ▸ hp.key⟩ n3 pk (e3 ▸ h.seeds)
      (fun g => by rw [e3, has_ksOf s2 (by rw [(h.sv g).2]; decide)]; exact h.sv g)
      (h_j_passes.trans (bit_congr (passes_iff adm.ok adm.me rd2)))
  vc_call k7
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h_j_run
  rw [r0] at q6
  vc_step 2
  vc_call (verdict_call O (Received op U P y ∧ (U.par P.hd).Form P.i (P.t.tr P.i).length (innerOf op U P rid y) ∧ OwnRun U P J y)
    (P.hd.kind = .batch) (r = 2) (badRun op U P y))
  vc
  have zs1 : (splice pub o pub'_0).size = pub.size := size_splice
  have ep : pxOf (splice (splice pub o pub'_0) 108800 pub') = pub' := pxOf_splice (by rw [zs1]; exact s1)
    (by rw [zs1]; exact sz_pub')
  have ex : sxOf (splice sec 85672 sec') = sec' := sxOf_splice s2 sz_sec'
  obtain ⟨v1, v2, v3⟩ := verdict_cases (U := U) (B := P.hd.kind = .batch) (T := r = 2)
    (S := Seals W U op P rid 2 (reply op U P y.1 y.2.1 y.2.2) hd ks pub' sec' kt res to) c0 fun a => ⟨(c1 a.1 a.2.1 a.2.2).1,
      fun b c => (c1 a.1 a.2.1 a.2.2).2.1 b fun g => c (q5.2 ⟨a.2.1, g⟩), fun b c => by
        obtain ⟨aft, g⟩ := c2.resolve_right fun g => g ⟨a.1, a.2.1, a.2.2, b, (q5.1 c).2⟩
        have q := q6 c
        split at g
        · next k =>
          rw [if_pos k] at q
          rw [g]
          exact seals_pass adm h.state.2.2.2.2.2.1 rd2 aft k (by simp)
            (fun k a => by have := (hold_facts hdr').1.1 a; rw [show (U.par P.hd).kind = P.hd.kind from rfl, k] at this; cases this) n3 q
        · next k =>
          rw [if_neg k] at q
          rw [g]
          exact seals_on adm hk.rid_eq.1 h.state rd2 aft k n3 (om_zero op P rid y h.om) rfl keys q2 q⟩
  rw [h_j_verdict]
  refine ⟨⟨by rw [size_splice, size_splice], size_splice⟩, ⟨(bp.splice n6).splice q1.bpx, bs.splice q1.bsx⟩,
    ⟨fun n g => by rw [rd_splice_out (.inl g), rd_splice_out (.inl (Nat.lt_of_lt_of_le g og))], fun n g => rd_splice_out (.inl g)⟩, by rw [ep, ex]; exact q1,
    fun n g => by rw [n4 n g, e1, rd_hdOf (Nat.lt_trans g (by decide))], fun c => absurd c (by decide), ⟨zk, bt, fun _ => e2⟩, ⟨p1, p2, p3, p4, p5, p6⟩, v1,
    fun g => ⟨v2 g, fun c => absurd c.1 (by decide)⟩, fun _ c => absurd c.1 (by decide), fun _ c => absurd c.1 (by decide),
    fun g _ _ => by rw [ep, ex, ← e3]; exact v3 g⟩
  all_goals first
    | with_reducible rfl
    | (rw [pxOf, size_splice]; done)
    | (rw [sxOf]; done)
    | (rw [hpre, hpre_0, h_j_receive, f1, h_same, hl, h_j_lenp, lb, h2]
       exact and_bits ⟨fun ⟨a, b, c, d⟩ => ⟨a, Classical.byContradiction fun g => d (q4.2 g), own.1 ⟨b, c⟩⟩,
         fun ⟨a, b, c⟩ => ⟨a, (own.2 c).1, (own.2 c).2, fun g => q4.1 g b⟩⟩)
    | exact same_bit Iff.rfl
    | exact (tells_eq h1').1.trans (same_bit Iff.rfl)
    | exact (tells_eq h1').2.1.trans (same_bit Iff.rfl)
    | exact (tells_eq h1').2.2.trans (same_bit Iff.rfl)
end Threshold.JPf
