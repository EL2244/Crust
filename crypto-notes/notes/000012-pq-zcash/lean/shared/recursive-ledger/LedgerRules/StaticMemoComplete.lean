import LedgerRules.LiveMemo
import LedgerRules.StaticMemoBinding
/-! Completeness of the static memo protocol. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open List Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Au : Auth} {low live ks nk x z lane} {q : Req (Note W) W} {p : Plan W}
/-- the outputs are the request's, each on its own pad -/
theorem build_outs (hP : P.Ok) (ow : P.own = false) (h : build o P Au low live ks x q z [] lane = some p) (hi : Keyed o P ks nk q) :
    p.q.hd.n.toNat = q.ins.length + q.outs.length ∧ ∃ ps : Nat → W,
      p.q.acts false ~ q.outs.zipIdx.map fun y => ⟨y.1.1, ps y.2, o.H DomainTagNumber.rcm [y.1.2.2, ps y.2], .ofNat y.1.2.1⟩ := by
  obtain ⟨d0, a0, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨d, a, c⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p, c', rfl⟩ := Option.map_eq_some_iff.1 c
  have pm := wired_ins ((draft_close (Au := Au) (low := low) hP a0).1 ▸ shuffle_perm (o := o) (d := d0))
  obtain ⟨ok, _, pi, _⟩ := close_ok hP (draft_ok (rg := False) hP a (fun y m => hi y (pm.mem_iff.1 m)) nofun).ok c'
  rw [draft_eq] at a; split at a
  · obtain ⟨gr, _, rfl⟩ := Option.map_eq_some_iff.1 a
    rw [bItems] at pi
    have ft : ∀ {α : Type} (l : List α), l.filter (fun _ => true) = l := fun _ => filter_eq_self.2 fun _ _ => rfl
    have ff : ∀ {α : Type} (l : List α), l.filter (fun _ => false) = [] := fun _ => filter_eq_nil_iff.2 fun _ _ => nofun
    have f : ∀ y, bFold P (wired q (d0.shuffle o)).1 y = false := fun y => by simp [bFold, ow]
    refine ⟨ok.n.1.trans (pi.length_eq.trans (by simp [bReal, bKept, iSp, iOu, f, ft, ff, pm.length_eq]; rfl)),
      bPsi o P (coin o (bCk o P ks x (wired q (d0.shuffle o)).1 z [] lane)) gr, ?_⟩
    refine (Perm.of_eq (ok.acts hP false)).trans (((pi.filter _).map _).trans (.of_eq ?_))
    simp [bReal, bKept, iSp, iOu, f, ft, ff, filter_map, Function.comp_def, bSp, bOu, Raw.res]; rfl
  · cases a
variable (o P live ks x q z lane) in
/-- the coin key of Build's second draft -/
def buildCk : W := ((draft o P live ks x q z [] none lane).map fun d => bCk o P ks x (wired q (d.shuffle o)).1 z [] lane).getD (zero o)
theorem build_ck (hP : P.Ok) {rg : Prop} (h : build o P Au low live ks x q z [] lane = some p) (hi : Keyed o P ks nk q)
    (hv : rg → ∀ y ∈ q.ins, y.2.v ≤ P.MAX) : ∃ all f, Built o P Au ks nk x q (buildCk o P live ks x z lane q) p all f rg := by
  obtain ⟨d0, a0, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨d, a, c⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p, c', rfl⟩ := Option.map_eq_some_iff.1 c
  have pm := wired_ins ((draft_close (Au := Au) (low := low) hP a0).1 ▸ shuffle_perm (o := o) (d := d0))
  rw [buildCk, a0, Option.map_some, Option.getD_some, ← draft_ck a]
  exact ⟨_, _, (build_ok' hP a c' (fun y m => hi y (pm.mem_iff.1 m)) fun r y m => hv r y (pm.mem_iff.1 m)).shut.perm pm⟩
theorem build_till (h : build o P Au low live ks x q z [] lane = some p) : q.ext.till < 2 ^ 32 := by
  obtain ⟨d0, a, _⟩ := Option.bind_eq_some_iff.1 h
  rw [draft_eq] at a; split at a
  · next g => simp only [bGuard, Bool.and_eq_true, decide_eq_true_eq] at g; exact g.1.2
  · cases a
namespace PS
variable {X : PS W} {full au vr} {r : Ask W} {ys ck j}
theorem req_inv (h : X.req o P full au vr x r = some (ck, j, ys, q)) : q.ins = r.ins ∧ q.pub = r.pub ∧ q.cap = r.cap.toNat ∧ q.ext = r.ext ∧
    q.chg = (pakV o au vr j).pk o P ∧ (∃ c, j = X.inn c) ∧ ∃ l : List (Payee W × U), ys = l.map (·.1) ∧
      q.outs = (q.chg, r.chg.toNat, X.seedC o vr j r.chg) :: l.map (fun y => (y.1.a.pk, y.2.toNat, seed o y.1.r (X.fp o y.1.a) y.2 y.1.text (PS.hr o y.1.a.ek y.1.a.pk))) ∧
      ∀ y ∈ ys, (∃ v, (y.a, v, y.text) ∈ r.to) ∧ y.own = X.inner y.a.j := by
  obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, _, rfl, by simp [Function.comp_def], fun y m => ?_⟩
  obtain ⟨_, m1, rfl⟩ := mem_map.1 m; obtain ⟨t, m2, rfl⟩ := mem_map.1 m1
  exact ⟨⟨_, fst_mem_of_mem_zipIdx m2⟩, rfl⟩
/-- what Build returns is a built plan that passes the device's check: pressN_ok, press_deposit, whole_live apply -/
theorem build_built (hP : P.Ok) (h : X.build o P Au full low live au vr x r = some (p, ys))
    (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o au vr y.1.2).pk o P) {rg : Prop} (hv : rg → ∀ y ∈ r.ins, y.2.v ≤ P.MAX) :
    ∃ ck j q all f, X.req o P full au vr x r = some (ck, j, ys, q) ∧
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
/-- keys from seeds pass the key test, and ciphertexts to keys that pass have the stated length -/
def Sized : Prop := (∀ ek m, ek.length = X.len → X.ok ek = true → (X.enc ek m).1.length = X.len) ∧ ∀ s, (X.ek s).length = X.len ∧ X.ok (X.ek s) = true
/-- the guard never bites: good addresses (public, or own inner ones), ciphertexts of the stated length, a memo within the cap, and no payee's seed
    opens the change output (apart: a collision of H_rcm, or of a key with a seed) -/
theorem build_answers (hP : P.Ok) (ow : P.own = false) (L : X.Law o) (ct : X.Sized)
    (a : X.req o P full au vr x r = some (ck, j, ys, q)) (b : ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x q r.z [] r.lane = some p)
    (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o au vr y.1.2).pk o P)
    (ad : ∀ y ∈ r.to, (X.has y.1.j = true ∨ X.inner y.1.j = true ∧ y.1.pk = (pakV o au vr y.1.j).pk o P) ∧
      y.2.2.length = X.t ∧ y.1.ek.length = X.len + 1 ∧ X.ok y.1.ek.tail = true)
    (sz : 3 + X.wide * slots P full p.q.hd ys.length ≤ 32768)
    (ap : ∀ n ∈ p.q.acts false, ∀ y ∈ ys, n.rcm = o.H DomainTagNumber.rcm [X.seedC o vr j r.chg, n.psi] → X.fits o n y = false) :
    (X.build o P Au full low live au vr x r).isSome = true := by
  obtain ⟨e1, _, _, _, ec, ⟨c, ej⟩, l, ey, eo, to⟩ := req_inv a
  have hk : Keyed o P (fun a => pakV o au vr a.2) (fun j => (pakV o au vr j).nk) q := fun y m => ⟨hi y (e1 ▸ m), rfl, rfl⟩
  obtain ⟨_, all, f, B⟩ := build_ok (rg := False) hP b hk nofun
  obtain ⟨n, ps, pm⟩ := build_outs hP ow b hk
  rw [eo, zipIdx_cons, map_cons, zipIdx_map, map_map] at pm
  have pay : ∀ y ∈ l.zipIdx (0 + 1), (ys.find? (X.fits o ⟨y.1.1.a.pk, ps y.2, o.H DomainTagNumber.rcm [seed o y.1.1.r (X.fp o y.1.1.a) y.1.2 y.1.1.text (PS.hr o y.1.1.a.ek y.1.1.a.pk), ps y.2],
      .ofNat y.1.2.toNat⟩)).isSome = true := fun y m =>
    find?_isSome.2 ⟨y.1.1, ey ▸ mem_map_of_mem (fst_mem_of_mem_zipIdx m), by simp [fits, note]⟩
  generalize he : ((p.q.outsAt P).filterMap fun x => (ys.find? (X.fits o x.1)).map (X.entry o (X.key o vr 1 0) · x.1 x.2)) = es
  have cnt : es.length = ys.length := by
    rw [← he, length_filterMap_eq_countP]; simp only [Option.isSome_map]
    refine (countP_map (p := fun n => (ys.find? (X.fits o n)).isSome) (f := fun x : Note W × Nat => x.1)).symm.trans ?_
    rw [outsAt_fst, pm.countP_eq, countP_cons_of_neg, countP_map]
    · exact (countP_eq_length.2 pay).trans (by simp [ey])
    simpa using fun y m => ap _ (pm.symm.subset (.head _)) y m rfl
  have ok : ∀ y ∈ ys, (X.has y.a.j = true ∨ X.inner y.a.j = true ∧ y.a.pk = (pakV o au vr y.a.j).pk o P) ∧ y.text.length = X.t ∧ y.a.ek.length = X.len + 1 ∧ X.ok y.a.ek.tail = true :=
    fun y m => let ⟨⟨_, t⟩, _⟩ := to y m; ad _ t
  generalize hs : (es ++ (range (slots P full p.q.hd es.length - es.length)).map fun i : Nat => X.filler fun k : Nat =>
    o.H DomainTagNumber.sco [ck, o.num i, o.num k]).foldr
    (insBy o fun e => o.H DomainTagNumber.sc (X.ct e)) [] = st
  have sp := hs ▸ srt_perm o _ _
  have wd : ∀ e ∈ st, e.length = X.wide := fun e m => (mem_append.1 (sp.subset m)).elim (fun m => by
      obtain ⟨u, _, g⟩ := mem_filterMap.1 (he ▸ m); obtain ⟨y, fy, rfl⟩ := Option.map_eq_some_iff.1 g
      have := (ok y (mem_of_find?_eq_some fy)).2
      simp [entry, mid, mask_len, ct.1 _ _ (by rw [length_tail, this.2.1]; rfl) this.2.2, wide, this.1]; omega)
    fun m => by obtain ⟨_, _, rfl⟩ := mem_map.1 m; simp [filler, ct.1 _ _ (ct.2 _).1 (ct.2 _).2, wide]
  have sl : st.length = slots P full p.q.hd ys.length := by
    have : ys.length ≤ slots P full p.q.hd ys.length := by
      unfold slots; split
      · have : (p.q.hd.coin == 0).toNat ≤ q.ins.length := by
          cases z : p.q.hd.coin == 0; exact Nat.zero_le _; exact let ⟨_, m, _⟩ := B.root (beq_iff_eq.1 z); length_pos_of_mem m
        have : q.outs.length = ys.length + 1 := by simp [eo, ey]
        have := Bool.toNat_le (!P.own); omega
      · exact Nat.le_refl _
    rw [sp.length_eq]; simp [cnt]; omega
  have fl : st.flatten.length = X.wide * st.length := by
    rw [length_flatten, map_congr_left wd, map_const', sum_replicate_nat, Nat.mul_comm]
  have pa := parse_put (o := o) (vr := vr) (A := (p.change o f).psi) (rcm := (p.change o f).rcm) (w := (p.change o f).v) (j := j) (v := r.chg) wd
  generalize hm : X.par o :: X.ownRec o vr _ _ _ j r.chg ++ st.flatten = m at pa
  have mi := mine_rec (P := P) (au := au) (h := (p.withMemo m).q.hd) L (show p.q.hd.As.getLast? = _ by
    have := (B.ok.cells_pos hP).1; have := B.ok.lenAs
    rw [getLast?_eq_getElem?, Plan.change, getD_eq_getElem?_getD, ← this, getElem?_eq_getElem (by omega)]; rfl) (ej ▸ L.inn.1) pa
  have ln : m.length = 3 + X.wide * slots P full p.q.hd ys.length := by rw [← hm, ← sl, ← fl]; simp [ownRec, mask_len]; omega
  obtain ⟨ls, hl⟩ := Option.isSome_iff_exists.1 (mapM_isSome (l := p.q.outsAt P) (g := fun x =>
      if X.isMine o P au vr (p.withMemo m).q.hd x.1 then some (kept o) else X.line o P ys au vr st x) fun u mu => by
    split; · rfl
    next g =>
    obtain e | m1 := mem_cons.1 (pm.subset (outsAt_fst p.q ▸ mem_map_of_mem mu))
    · exact absurd (by rw [isMine, mi, e]; simp [ec]) g
    · obtain ⟨y, my, e⟩ := mem_map.1 m1
      obtain ⟨y', fy⟩ := Option.isSome_iff_exists.1 (show (ys.find? (X.fits o u.1)).isSome = true from e ▸ pay y my)
      have m' := mem_of_find?_eq_some fy
      exact Option.isSome_iff_exists.2 ⟨_, (line_iff hP.on).2 ⟨y', fy, ⟨by
          rw [(to _ m').2]; exact (ok _ m').1.elim (fun h => by rw [has_out h]; exact h) fun h => by simp [h.1],
        (ok _ m').2.1, (ok _ m').2.2, beq_iff_eq.1 (find?_some (p := X.fits o u.1) fy),
        sp.symm.subset (mem_append_left _ (he ▸ mem_filterMap.2 ⟨u, mu, by rw [fy]; rfl⟩)), fun t =>
        (ok _ m').1.elim (fun h => by rw [(to _ m').2, has_out h] at t; cases t) (·.2)⟩, rfl⟩⟩)
  have ch : X.chk o P ys au vr (p.withMemo m).q = some _ := (chk_iff hP.on).2 ⟨_, ls, pa, by
      show p.q.plain = true
      rw [SReq.plain, ← all_flatMap, B.ok.flat hP, all_map]; exact all_eq_true.2 fun a m => by simp [(B.ok.item a m).nv],
    fun n e => ⟨_, mi, by cases (B.ok.chg hP).symm.trans e; rw [← ec, ← B.fee.1]; rfl⟩, (mapM_zip.1 hl).1,
    fun x m => by have := (mapM_zip.1 hl).2 x m; split at this <;> simp_all, rfl⟩
  simp only [build, a, b, memo, B.ok.chg hP, he, hs, hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp [guard, ln, ch, sz]
/-- the premise ap, from the calls of the outputs' rcm and seeds -/
theorem apart_of {D n v} {y : Payee W} (c : NC o.H (zero o) D) (k : [(DomainTagNumber.rcm, [X.seedC o vr j v, n.psi]), (DomainTagNumber.rcm, [seed o y.r (X.fp o y.a) n.v y.text (PS.hr o y.a.ek y.a.pk), n.psi]),
    (DomainTagNumber.sk, [X.key o vr 2 0, X.par o, o.num (6 : Nat), o.num (j + 2 ^ 128 * v.toNat : Nat)]), (DomainTagNumber.ss, [y.r, X.fp o y.a, (val o).n n.v, o.H DomainTagNumber.stx y.text, PS.hr o y.a.ek y.a.pk])] ⊆ D)
    (e : n.rcm = o.H DomainTagNumber.rcm [X.seedC o vr j v, n.psi]) : X.fits o n y = false := Bool.eq_false_iff.2 fun f => by
  simp only [cons_subset] at k
  have := (cons.inj (c.args k.1 k.2.1 (e.symm.trans (congrArg Note.rcm (beq_iff_eq.1 f)))).2).1
  exact absurd (c.args k.2.2.1 k.2.2.2.1 this).1 (by decide)
/-- any live note of the account can be moved to change, keeping any cap: Build answers from keys, note and coins -/
theorem sweep_answers (hP : P.Ok) (ow : P.own = false) (L : X.Law o) (ct : X.Sized) (hN : 2 ≤ P.maxN)
    {a : Acct} {m : Note W} {cap chg : U} (pk : m.pk = (pakV o au vr a.2).pk o P) (v : m.v ≤ P.MAX) (e : cap.toNat + chg.toNat = m.v.toNat)
    (lv : live ((pakV o au vr a.2).mkk o P m) = true) (w : x + P.win.toNat + 1 < 2 ^ 64) :
    (X.build o P Au full low live au vr x ⟨[(a, m)], [], 0, cap, chg, {}, lane, z⟩).isSome = true := by
  have v := UInt64.le_iff_toNat_le.1 v
  have dr : ∀ (l : W → Bool) c s mm, l ((pakV o au vr a.2).mkk o P m) = true → List.length mm ≤ 2 → (draft o P l (fun a => pakV o au vr a.2) x
      ⟨[(a, m)], [(c, chg.toNat, s)], 0, cap.toNat, c, mm, {}⟩ z [] none lane).isSome = true := fun l c s mm h k => by
    rw [draft_eq, if_pos]; rfl
    simp [bGuard, bTot, bW, bN, bOuts, bFold, ow, sumO, sumV, h, UInt64.size]; omega
  obtain ⟨d, a0⟩ := Option.isSome_iff_exists.1 (dr (fun _ => true) (zero o) (zero o) [X.par o, o.num full.toNat] rfl (Nat.le_refl _))
  have rq : X.req o P full au vr x ⟨[(a, m)], [], 0, cap, chg, {}, lane, z⟩ = some _ := Option.bind_eq_some_iff.2 ⟨d, a0, rfl⟩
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
end PS
end LedgerRules.ChainCircuits
