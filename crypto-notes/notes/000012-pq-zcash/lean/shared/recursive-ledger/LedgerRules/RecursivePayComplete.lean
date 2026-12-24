import LedgerRules.SeedSpendable
import LedgerRules.EitherVersionCredit
/-! Completeness of the recursive design: Build answers, the device signs, the node accepts; spendable from seed and public data. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open List Safe
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Au : Auth} {low live ks nk x z lane} {q : Req (Note W) W} {p : Plan W}
namespace PD
open PS
variable {X : PD W} {full au vr} {r : PS.Ask W} {ys ck j}
/-- what Build returns is a built plan that passes the device's check: pressN_ok, press_deposit, whole_live apply -/
theorem build_built (hP : P.Ok) (h : X.build o P Au full low live au vr x r = some (p, ys))
    (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o au vr y.1.2).pk o P) {rg : Prop} (hv : rg → ∀ y ∈ r.ins, y.2.v ≤ P.MAX) :
    ∃ ck j q all f, X.s.req o P full au vr x r = some (ck, j, ys, q) ∧
      Built o P Au (fun a => pakV o au vr a.2) (fun j => (pakV o au vr j).nk) x { q with memo := p.q.hd.memo }
        (buildCk o P live (fun a => pakV o au vr a.2) x r.z r.lane q) p all f rg ∧
      p.q.hd.memo.length ≤ 32768 ∧ p.q.hd.till.toNat < 2 ^ 32 ∧ (X.chk o P ys au vr p.q).isSome = true := by
  obtain ⟨⟨ck, j, ys, q⟩, a, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p, b, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, g, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have g := gd.1 g
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g
  obtain ⟨e1, _⟩ := req_inv a
  obtain ⟨all, f, B⟩ := build_ck (nk := fun j => (pakV o au vr j).nk) hP b (fun y m => ⟨hi y (e1 ▸ m), rfl, rfl⟩) (e1 ▸ hv)
  exact ⟨ck, j, q, all, f, a, B.withMemo m _ (by omega), g.1.1, B.hd.2.2.2 ▸ build_till b, g.2⟩
theorem build_lane (h : X.build o P Au full low live au vr x r = some (p, ys)) : p.q.hd.lane = r.lane := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p, b, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  obtain ⟨_, _, b⟩ := Option.bind_eq_some_iff.1 b
  obtain ⟨d, a, c⟩ := Option.bind_eq_some_iff.1 b
  obtain ⟨p, c', rfl⟩ := Option.map_eq_some_iff.1 c
  rw [draft_eq] at a; split at a
  · obtain ⟨gr, _, rfl⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨_, _, c'⟩ := Option.bind_eq_some_iff.1 c'
    obtain ⟨_, _, c'⟩ := Option.bind_eq_some_iff.1 c'
    cases c'; rfl
  · cases a
variable (X) in
/-- (u, v), on trimmed seeds, and b have the stated lengths -/
def Sized : Prop := (∀ j ek m ad, ek.length = X.le → (X.enc j ek (X.mu m) ad).2.length = X.lc) ∧ ∀ s j g, (X.addr s j g).length + 1 = X.le
/-- issued and own addresses meet the length premise of Build's answer -/
theorem payable (ct : X.Sized) {au vr z j} : (X.adr o P au vr j).ek.length = X.le + 1 ∧ (X.self o P au vr z).ek.length = X.le + 1 := ⟨congrArg (· + 1) (ct.2 ..), congrArg (· + 1) (ct.2 ..)⟩
/-- the guard never bites: good addresses (public, or own inner ones), ciphertexts of the stated length, a memo within the cap, and no payee's seed
    opens the change output (apart: a collision of H_rcm, or of a key with a seed) -/
theorem build_answers (hP : P.Ok) (ow : P.own = false) (L : X.s.Law o) (ct : X.Sized)
    (a : X.s.req o P full au vr x r = some (ck, j, ys, q)) (b : ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x q r.z [] r.lane = some p)
    (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o au vr y.1.2).pk o P)
    (ad : ∀ y ∈ r.to, (X.s.has y.1.j = true ∨ X.s.inner y.1.j = true ∧ y.1.pk = (pakV o au vr y.1.j).pk o P) ∧
      y.2.2.length = X.t ∧ y.1.ek.length = X.le + 1)
    (sz : 3 + X.s.wide * slots P full p.q.hd ys.length ≤ 32768)
    (ap : ∀ n ∈ p.q.acts false, ∀ y ∈ ys, n.rcm = o.H DomainTagNumber.rcm [X.s.seedC o vr j r.chg, n.psi] → X.s.fits o n y = false) :
    (X.build o P Au full low live au vr x r).isSome = true := by
  obtain ⟨e1, _, _, _, ec, ⟨c, ej⟩, l, ey, eo, tt⟩ := req_inv a
  have hk : Keyed o P (fun a => pakV o au vr a.2) (fun j => (pakV o au vr j).nk) q := fun y m => ⟨hi y (e1 ▸ m), rfl, rfl⟩
  obtain ⟨_, all, f, B⟩ := build_ok (rg := False) hP b hk nofun
  obtain ⟨n, ps, pm⟩ := build_outs hP ow b hk
  rw [eo, zipIdx_cons, map_cons, zipIdx_map, map_map] at pm
  have pay : ∀ y ∈ l.zipIdx (0 + 1), (ys.find? (X.s.fits o ⟨y.1.1.a.pk, ps y.2, o.H DomainTagNumber.rcm [seed o y.1.1.r (X.s.fp o y.1.1.a) y.1.2 y.1.1.text (PS.hr o y.1.1.a.ek y.1.1.a.pk), ps y.2],
      .ofNat y.1.2.toNat⟩)).isSome = true := fun y m =>
    find?_isSome.2 ⟨y.1.1, ey ▸ mem_map_of_mem (fst_mem_of_mem_zipIdx m), by simp [fits, note]⟩
  generalize he : ((p.q.outsAt P).filterMap fun x => (ys.find? (X.s.fits o x.1)).map (X.entry o (X.s.key o vr 1 0) (X.lab o p.q.hd) · x.1 x.2)) = es
  have cnt : es.length = ys.length := by
    rw [← he, length_filterMap_eq_countP]; simp only [Option.isSome_map]
    refine (countP_map (p := fun n => (ys.find? (X.s.fits o n)).isSome) (f := fun x : Note W × Nat => x.1)).symm.trans ?_
    rw [outsAt_fst, pm.countP_eq, countP_cons_of_neg, countP_map]
    · exact (countP_eq_length.2 pay).trans (by simp [ey])
    simpa using fun y m => ap _ (pm.symm.subset (.head _)) y m rfl
  have ok : ∀ y ∈ ys, (X.s.has y.a.j = true ∨ X.s.inner y.a.j = true ∧ y.a.pk = (pakV o au vr y.a.j).pk o P) ∧ y.text.length = X.t ∧ y.a.ek.length = X.le + 1 :=
    fun y m => let ⟨⟨_, t⟩, _⟩ := tt y m; ad _ t
  generalize hs : (es ++ (range (slots P full p.q.hd es.length - es.length)).map fun i : Nat => X.filler fun k : Nat =>
    o.H DomainTagNumber.sco [o.H DomainTagNumber.sco [ck, o.num i, o.num k], (p.change o f).psi]).foldr
    (insBy o fun e => o.H DomainTagNumber.sc (X.s.ct e)) [] = st
  have sp := hs ▸ srt_perm o _ _
  have wd : ∀ e ∈ st, e.length = X.s.wide := fun e m => (mem_append.1 (sp.subset m)).elim (fun m => by
      obtain ⟨u, _, g⟩ := mem_filterMap.1 (he ▸ m); obtain ⟨y, fy, rfl⟩ := Option.map_eq_some_iff.1 g
      have := (ok y (mem_of_find?_eq_some fy)).2
      simp [entry, wrap, coin, mid, mask_len, ct.1 _ _ _ _ (length_tail.trans (congrArg (· - 1) this.2)), this.1]; show _ = 6 + X.t + X.lc; omega)
    fun m => by obtain ⟨_, _, rfl⟩ := mem_map.1 m; simp [filler]
  have sl : st.length = slots P full p.q.hd ys.length := by
    have : ys.length ≤ slots P full p.q.hd ys.length := by
      unfold slots; split
      · have : (p.q.hd.coin == 0).toNat ≤ q.ins.length := by
          cases z : p.q.hd.coin == 0; exact Nat.zero_le _; exact let ⟨_, m, _⟩ := B.root (beq_iff_eq.1 z); length_pos_of_mem m
        have : q.outs.length = ys.length + 1 := by simp [eo, ey]
        have := Bool.toNat_le (!P.own); omega
      · exact Nat.le_refl _
    rw [sp.length_eq]; simp [cnt]; omega
  have fl : st.flatten.length = X.s.wide * st.length := by
    rw [length_flatten, map_congr_left wd, map_const', sum_replicate_nat, Nat.mul_comm]
  have pa := parse_put (o := o) (vr := vr) (A := (p.change o f).psi) (rcm := (p.change o f).rcm) (w := (p.change o f).v) (j := j) (v := r.chg) wd
  generalize hm : X.s.par o :: X.s.ownRec o vr _ _ _ j r.chg ++ st.flatten = m at pa
  have mi := mine_rec (P := P) (au := au) (h := (p.withMemo m).q.hd) L (show p.q.hd.As.getLast? = _ by
    have := (B.ok.cells_pos hP).1; have := B.ok.lenAs
    rw [getLast?_eq_getElem?, Plan.change, getD_eq_getElem?_getD, ← this, getElem?_eq_getElem (by omega)]; rfl) (ej ▸ L.inn.1) pa
  have ln : m.length = 3 + X.s.wide * slots P full p.q.hd ys.length := by rw [← hm, ← sl, ← fl]; simp [ownRec, mask_len]; omega
  obtain ⟨ls, hl⟩ := Option.isSome_iff_exists.1 (mapM_isSome (l := p.q.outsAt P) (g := fun x =>
      if X.s.isMine o P au vr (p.withMemo m).q.hd x.1 then some (kept o) else X.line o P ys au vr (X.lab o (p.withMemo m).q.hd) st x) fun u mu => by
    split; · rfl
    next g =>
    obtain e | m1 := mem_cons.1 (pm.subset (outsAt_fst p.q ▸ mem_map_of_mem mu))
    · exact absurd (by rw [isMine, mi, e]; simp [ec]) g
    · obtain ⟨y, my, e⟩ := mem_map.1 m1
      obtain ⟨y', fy⟩ := Option.isSome_iff_exists.1 (show (ys.find? (X.s.fits o u.1)).isSome = true from e ▸ pay y my)
      have m' := mem_of_find?_eq_some fy
      exact Option.isSome_iff_exists.2 ⟨_, (line_iff hP.on).2 ⟨y', fy, ⟨by
          rw [(tt _ m').2]; exact (ok _ m').1.elim (fun h => by rw [has_out h]; exact h) fun h => by simp [h.1],
        (ok _ m').2.1, (ok _ m').2.2, beq_iff_eq.1 (find?_some (p := X.s.fits o u.1) fy),
        sp.symm.subset (mem_append_left _ (he ▸ mem_filterMap.2 ⟨u, mu, by rw [fy]; rfl⟩)), fun t =>
        (ok _ m').1.elim (fun h => by rw [(tt _ m').2, has_out h] at t; cases t) (·.2)⟩, rfl⟩⟩)
  have ch : X.chk o P ys au vr (p.withMemo m).q = some _ := (chk_iff hP.on).2 ⟨_, ls, pa, by
      show p.q.plain = true
      rw [SReq.plain, ← all_flatMap, B.ok.flat hP, all_map]; exact all_eq_true.2 fun a m => by simp [(B.ok.item a m).nv],
    fun n e => ⟨_, mi, by cases (B.ok.chg hP).symm.trans e; rw [← ec, ← B.fee.1]; rfl⟩, (mapM_zip.1 hl).1,
    fun x m => by have := (mapM_zip.1 hl).2 x m; split at this <;> simp_all, rfl⟩
  simp only [build, a, b, memo, B.ok.chg hP, he, hs, hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp [guard, ln, ch, sz]
/-- any live note of the account can be moved to change, keeping any cap: Build answers from keys, note and coins -/
theorem sweep_answers (hP : P.Ok) (ow : P.own = false) (L : X.s.Law o) (ct : X.Sized) (hN : 2 ≤ P.maxN)
    {a : Acct} {m : Note W} {cap chg : U} (pk : m.pk = (pakV o au vr a.2).pk o P) (v : m.v ≤ P.MAX) (e : cap.toNat + chg.toNat = m.v.toNat)
    (lv : live ((pakV o au vr a.2).mkk o P m) = true) (w : x + P.win.toNat + 1 < 2 ^ 64) :
    (X.build o P Au full low live au vr x ⟨[(a, m)], [], 0, cap, chg, {}, lane, z⟩).isSome = true := by
  have v := UInt64.le_iff_toNat_le.1 v
  have dr : ∀ (l : W → Bool) c s mm, l ((pakV o au vr a.2).mkk o P m) = true → List.length mm ≤ 2 → (draft o P l (fun a => pakV o au vr a.2) x
      ⟨[(a, m)], [(c, chg.toNat, s)], 0, cap.toNat, c, mm, {}⟩ z [] none lane).isSome = true := fun l c s mm h k => by
    rw [draft_eq, if_pos]; rfl
    simp [bGuard, bTot, bW, bN, bOuts, bFold, ow, sumO, sumV, h, UInt64.size]; omega
  obtain ⟨d, a0⟩ := Option.isSome_iff_exists.1 (dr (fun _ => true) (zero o) (zero o) [X.s.par o, o.num full.toNat] rfl (Nat.le_refl _))
  have rq : X.s.req o P full au vr x ⟨[(a, m)], [], 0, cap, chg, {}, lane, z⟩ = some _ := Option.bind_eq_some_iff.2 ⟨d, a0, rfl⟩
  obtain ⟨p, b⟩ := Option.isSome_iff_exists.1 (build_some (Au := Au) (low := low) hP (dr live _ _ [] lv (Nat.zero_le _)))
  have hi : ∀ y ∈ [(a, m)], y.2.pk = (pakV o au vr y.1.2).pk o P := fun y h => by cases mem_singleton.1 h; exact pk
  have hk := fun y h => And.intro (hi y h) (And.intro (rfl : au = au) (rfl : (pakV o au vr y.1.2).nk = _))
  refine build_answers hP ow L ct rq b hi nofun ?_ nofun
  obtain ⟨_, _, _, B⟩ := build_ok (nk := fun j => (pakV o au vr j).nk) (rg := False) hP b hk nofun
  simp [slots, (build_outs (nk := fun j => (pakV o au vr j).nk) hP ow b hk).1, B.hd.2.2.1, ow]
/-- The device answers on what Build returns -/
theorem build_press (hP : P.Ok) {d sd} {c : Card W} (h : X.build o P Au full low live (c.avk o d sd) (c.view o sd) x r = some (p, ys))
    (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o (c.avk o d sd) (c.view o sd) y.1.2).pk o P) {R : ChainCircuits.Reads W} {y s ln own}
    (e : R.surplus o P p.q.hd y = some s) (nz : ∀ u ∈ y, R.dig u ≠ zero o) : ∃ t,
    pressL o P d sd R (X.chk o P ys) c (c.tag o d sd) ln own p.q y = some t ∧ t.1.1.2.2 = if r.ins = [] then [] else [(c.key, p.q.msg o P)] := by
  obtain ⟨_, _, q, _, _, a, B, _, _, k⟩ := build_built (rg := False) hP h hi nofun
  have e1 := (req_inv a).1
  obtain ⟨ls, k⟩ := Option.isSome_iff_exists.1 k
  have z : y.all (R.dig · != zero o) = true := (Option.all_eq_true ..).2 fun u m => bne_iff_ne.2 (nz u m)
  split
  · obtain ⟨t, a, b⟩ := press_deposit (ln := ln) hP B (e1.trans ‹_›) k (chk_len hP.on k) e
    exact ⟨_, by rw [pressL, a, z, Bool.or_true]; rfl, b⟩
  · obtain ⟨t, a, b⟩ := pressN_ok (ln := ln) hP B rfl (fun g => ‹¬ _› (e1.symm.trans g)) k (chk_len hP.on k) e
    exact ⟨_, by rw [pressL, a, z, Bool.or_true]; rfl, b⟩
end PD
end
open Safe.Fam
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
local notation "QQ" => Fam.at' FF (length ch)
local notation "GG" => upH H0 (Fam.h FF (length ch))
theorem whole_payD {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) (wi : (QQ).Wide) (hm : (QQ).C ≤ (v ch.length).m)
    (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d) {Y : PD W4} {Au' full low live au vr x r p ys sig fee n c j q}
    (a : Y.s.req oK QQ full au vr x r = some (c, j, ys, q))
    (b : Y.build oK QQ Au' full low live au vr x r = some (p, ys)) (le : n ≤ ch.length)
    (ins : ∀ y ∈ r.ins, accept oK P H0 (now FF ch) (pakV oK au vr y.1.2) y.2 = true ∧ (∃ l ∈ (now FF ch).leaves.take n, y.2.cm oK ∈ l) ∧
      min (QQ).C r.ins.length * (P.x n - (now FF ch).born P (y.2.cm oK)) ≤ (v ch.length).R)
    (coin : r.ext.coin = 0 ∨ ∀ y ∈ Safe.bodies (ch.map (·.1)), y.coin ≠ r.ext.coin) (till : r.ext.till = 0 ∨ ch.length ≤ r.ext.till)
    (age : ch.length < (P.x n + 2) * P.E) (win : (QQ).win = 0 ∨ P.x n ≤ x + (QQ).win.toNat) (hfee : fee ≤ r.cap.toNat)
    (room : ch.length + 1 < 2 ^ P.dH)
    (hs : sig.map Row.shape = ((FF).Au ch.length).shape ∧ (QQ).ok (((FF).Au ch.length).met (val oK) p.au (p.q.msg oK QQ) sig) = true) :
    LivesOr net chid pk Kp ad k ch X B L Lb Check xs s (fun a => pakV oK au vr a.2) (fun j => (pakV oK au vr j).nk) { q with memo := p.q.hd.memo }
      (buildCk oK QQ live (fun a => pakV oK au vr a.2) x r.z r.lane q) p sig fee n := by
  obtain ⟨_, _, _, _, _, a', Bt, _, t, _⟩ := PD.build_built (rg := ∀ y ∈ r.ins, y.2.v ≤ P.MAX) ((FF).ok _) b (fun y m => by
    have := (ins y m).1
    simp only [accept, k.base.1.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1) id
  cases a.symm.trans a'
  obtain ⟨e1, _, e3, e4, _⟩ := PS.req_inv a
  rw [← e1] at ins Bt; rw [← e4] at coin till; rw [← e3] at hfee
  exact whole_live k tr hB h wi hm wd (q := { q with memo := p.q.hd.memo }) Bt.range le ins coin ⟨till, t⟩ age win hfee room hs
omit k in
/-- what the wallet credits passes Scan at its index -/
theorem creditD_scan {W} [DecidableEq W] {o : Ops W} {P Hs Xs au vr} {a : Arch W (Hist.S Hs W)} {c ms n} (h : n ∈ creditD o P Hs Xs au vr a c ms) :
    ∃ g ∈ foundD o P Xs au vr c ms, g.nt = n ∧ accept o P Hs a (pakV o au vr g.j) n = true :=
  let ⟨g, m, e⟩ := mem_map.1 (mem_eraseDups.1 h); ⟨g, (mem_filter.1 m).1, e, e ▸ (mem_filter.1 m).2⟩
/-- Card from the seed; a note m that passes Scan at index j, at most R epochs old; coins z. Build answers, the device signs once
    under the card's key, that signature meets the policy, and at every fee up to the cap the plan lives, or a hash breaks. -/
theorem whole_seedD {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) (wi : (QQ).Wide) (hm : (QQ).C ≤ (v ch.length).m)
    (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d) (dl : (QQ).own = false ∧ 2 ≤ (QQ).maxN ∧ (QQ).win.toNat < 2 ^ 63 ∧
      0 < (v ch.length).r ∧ ad ≤ 64) (room : ch.length + 1 < 2 ^ P.dH) {Y : PD W4} (law : Y.s.Law oK) (ct : Y.Sized)
    {KL sd i LZ c en} (e : enrol1 oK QQ KL ad sd i LZ = some (c, en)) {j m} {cap chg : U} (full low z) (R : ChainCircuits.Reads W4)
    (acc : accept oK P H0 (now FF ch) (pakV oK (c.avk oK ad sd) (c.view oK sd) j) m = true) (val' : m.v ≤ P.MAX ∧ cap.toNat + chg.toNat = m.v.toNat)
    (age : P.x ch.length - (now FF ch).born P (m.cm oK) ≤ (v ch.length).R) :
    let au := c.avk oK ad sd; let vr := c.view oK sd; let x := (ch.length - 1) / P.E; let live := (now FF ch).live oK P H0
    let r : PS.Ask W4 := ⟨[((0, j), m)], [], 0, cap, chg, {}, zero oK, z⟩
    let sig := (⟨1, [KL (c.seed oK sd)], (oK).H DomainTagNumber.hv [vr]⟩ : Quo W4).rows oK (v ch.length).r ad [0]
    ∃ p ys c0 j0 q t, Y.build oK QQ ((FF).Au ch.length) full low live au vr x r = some (p, ys) ∧ Y.s.req oK QQ full au vr x r = some (c0, j0, ys, q) ∧
      pressL oK QQ ad sd R (Y.chk oK QQ ys) c en none false p.q none = some t ∧
      ((FF).Au ch.length).ports (val oK) p.au (p.q.msg oK QQ) sig ⊆ t.1.1.2.2 ∧ ∀ fee ≤ cap.toNat,
      LivesOr net chid pk Kp ad k ch X B L Lb Check xs s (fun a => pakV oK au vr a.2) (fun j => (pakV oK au vr j).nk) { q with memo := p.q.hd.memo }
        (buildCk oK QQ live (fun a => pakV oK au vr a.2) x r.z r.lane q) p sig fee ch.length := by
  intro au vr x live r sig
  have hQ : (QQ).Ok := (FF).ok ch.length
  have ac := acc
  simp only [accept, k.base.1.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem] at ac
  have : x ≤ ch.length - 1 := Nat.div_le_self ..
  have := Nat.pow_le_pow_right (n := 2) (by omega) k.base.1.d.2
  obtain ⟨⟨p, ys⟩, b⟩ := Option.isSome_iff_exists.1 (PD.sweep_answers (Au := (FF).Au ch.length) (full := full) (low := low) (live := live)
    (x := x) (z := z) (lane := zero oK) (a := (0, j)) hQ dl.1 law ct dl.2.1 ac.1.1 val'.1 val'.2 ac.2 (by have := dl.2.2.1; omega))
  have hi : ∀ y ∈ r.ins, y.2.pk = (pakV oK au vr y.1.2).pk oK QQ := fun y g => by cases mem_singleton.1 g; exact ac.1.1
  obtain ⟨c0, j0, q, _, _, a, Bt, _⟩ := PD.build_built (rg := False) hQ b hi nofun
  obtain ⟨e1, e2, _, e4, _⟩ := PS.req_inv a
  obtain ⟨rfl, hs, po⟩ := single_rows e dl.2.2.2.1 (k.each ch.length).2 dl.2.2.2.2 (p.q.msg oK QQ)
  obtain ⟨t, pr, sg⟩ := PD.build_press (ln := none) (own := false) hQ b hi
    (no_section R (PD.build_lane b) (Bt.hd.2.2.1.trans (congrArg Ext.coin e4)) (Bt.hd.1.trans e2)) nofun
  have pa : p.au = au := (Bt.au.resolve_right fun g => cons_ne_nil _ _ (e1.symm.trans g.1)).2.2
  have ln := congrArg length h.split.1.toNode.split.1.arch.2.2
  have u := P.x_hi ch.length; have := k.base.1.lag
  have wx : P.x ch.length ≤ x := Nat.div_le_div_right (Nat.sub_le ..)
  rw [← show p.au = c.avk oK ad sd from pa] at hs
  refine ⟨p, ys, c0, j0, q, t, b, a, pr, by rw [sg, if_neg (cons_ne_nil _ _)]; exact po, fun fee hf => ?_⟩
  refine whole_payD (r := r) (sig := sig) k tr hB h wi hm wd a b (Nat.le_refl _) (fun y g => ?_) (.inl rfl) (.inl rfl)
    (by rw [Nat.add_mul] at u ⊢; omega) (.inr (Nat.le_add_right_of_le wx)) hf room hs
  cases mem_singleton.1 g
  refine ⟨acc, by rw [take_of_length_le (by simpa [leavesM] using Nat.le_of_eq ln)]; exact ac.1.2, ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right ..)) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _)) age)
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.PD.build_answers
#print axioms LedgerRules.ChainCircuits.PD.build_press
#print axioms LedgerRules.ChainCircuits.whole_payD
#print axioms LedgerRules.ChainCircuits.whole_seedD
