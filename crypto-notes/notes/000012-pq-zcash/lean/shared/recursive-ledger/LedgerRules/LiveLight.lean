import LedgerRules.LiveCache
/-! The light host: Scan and the spent test from the pruned state and hostile advice agree with the archive. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open Safe List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth} {a : Arch W (Hs.S W)} {N : Slot o P Hs}
  {D : List (Call W)} {spent : Note W → Prop} {used : Nat → Prop} {n : Nat} {an : Anc W} {k : PK W} {m : Note W}
variable (o P Hs D) in
/-- more of integrity: no word is 0; a spent note was shown under an anchor above its birth -/
structure GuardAnchor (lv : List (List W)) (vs : List (View W)) (spent : Note W → Prop) : Prop where
  nz : ∀ d ∈ shown (acts vs), d.2 ≠ zero o
  tree : ∀ n, tree2C o (zero o) DomainTagNumber.nd P.dH P.dI (lv.take n) ⊆ D
  first : ∀ {k n l} {i : Nat}, openC o k n ⊆ D → n.pk = k.pk o P → spent n → lv[i]? = some l → n.cm o ∈ l →
    ∃ g ∈ actsT vs, Shows o Hs (k.mkk o P n) g.2 ∧ ∃ n1 ≤ g.1, P.x n1 = g.2.1 ∧ i / P.E ≤ (n1 - 1) / P.E
theorem guard2_fam (c : Cx o P D) {Sg lv vs Z M} {F : Fam o P Hs} (H : F.Ok Sg D lv vs Z M) (t) :
    GuardAnchor o (F.at' t) (upH Hs (F.h t)) D lv vs fun n => ∃ z ∈ Z, n ∈ (F.mv z).ins where
  nz _ m := let ⟨z, mz, _, ma, e⟩ := H.shown c m; (H.body z mz).1.word_nz (Fam.cx c _) ma e
  tree := H.tree
  first := fun {k n l i} oc pk ⟨z, mz, m⟩ el g => by
    obtain ⟨a, ma, e⟩ := mem_map.1 m
    obtain ⟨m1, s⟩ := mem_filter.1 ma
    obtain ⟨h, an⟩ := H.body z mz
    obtain ⟨_, _, p⟩ := h.ap m1
    have e : a.cm o P = n.cm o := (note_cm s).symm.trans (congrArg _ e)
    obtain ⟨_, _, u, mu, e1, _, _, e2, r⟩ := H.birth c h an ma
    obtain ⟨v, mv, e3, cv, e4, _⟩ := H.made c el g ⟨_, oc (.head _), rfl⟩
    obtain ⟨q2, q3, q4, _⟩ := sp_eq (o := o) c.ok.on s a.rho
    have pc : posC o P a.rho a.p ⊆ D := p.pos
    obtain ⟨f1, f2, _⟩ := c.cm (pc (.head _)) (oc (.head _)) e
    cases H.psi c mu mv (e2.trans (q4.symm.trans (f2.trans (c.cm cv (oc (.head _)) e3).2.1.symm)))
    refine ⟨(z.t, z.b.x.toNat, a.g), H.actsT ▸ mem_flatMap.2 ⟨z, mz, mem_map_of_mem (h.aps_pairs (Fam.cx c _) ▸ mem_map_of_mem m1)⟩,
      (show a.mkk o P = k.mkk o P n from ?_) ▸ (p.shows (Fam.cx c _) s :), (show u.b = i / P.E from e4) ▸ r⟩
    have pk : n.pk = k.pk o P := pk
    simp only [posC, openC, s, ite_true, cons_subset] at pc oc
    obtain ⟨e3, e4⟩ := c.two pc.2.2.2.1 oc.2.1 (q3 ▸ f1)
    rw [q2, pk, PK.pk, Safe.u_on c.ok.on] at e4
    obtain ⟨e5, e6⟩ := c.two pc.2.2.1 oc.2.2.1 e4
    have e7 : a.p.x = k.nk := by simpa using (c.nc.args pc.2.1 oc.2.2.2.1 e6).2
    simp [AP.mkk, Pos.mkk, PK.mkk, e3, e5, e7, ← f2, q4]
theorem guard2_of (c : Cx o P D) {Sg lv vs Z} (H : COk Au N Sg D lv vs Z) :
    GuardAnchor o P Hs D lv vs fun n => ∃ z ∈ Z, n ∈ (z.mv o P).ins := guard2_fam c (H.fam c) 0
/-- the calls of one test of a note at index x along path q -/
def testC (S : SC o P Hs) (vs : List (View W)) (k : PK W) (m : Note W) (q : Path W Bool) (x : Nat) : List (Call W) :=
  openC o k m ++ climbC o DomainTagNumber.nd (m.cm o) q ++ S.nfC (k.mkk o P m) (.ofNat x) ++ S.nfC (k.mkk o P m) (.ofNat x + 1) ++
    S.fileC (vs ++ [probe o Hs (k.mkk o P m) x])
theorem probe_fits (hP : P.Ok) (hN : 0 < P.maxN) {t mk} (l : n ≤ t) (age : t ≤ Hs.exp (P.x n)) (room : t + 1 < 2 ^ P.dH) :
    Fits P Hs t (probe o Hs mk (P.x n)) :=
  ⟨room, by have := hP.room; show 1 < _; omega, fun g q => by cases mem_singleton.1 q; exact ⟨P.x_mono l, age⟩⟩
/-- a path to anchor n, rows under its history root and the window test: the note is filed and unspent, whoever gave the advice -/
theorem ArchOk.clear (c : ArchOk o P Hs a) (cx : Cx o P D) (H : GuardAnchor o P Hs D a.leaves a.views spent) (hN : 0 < P.maxN)
    (e : a.ancs[n]? = some an) (age : a.views.length ≤ Hs.exp (P.x n)) (room : a.views.length + 1 < 2 ^ P.dH) {q ps rows}
    (d : testC N.sc a.views k m q (P.x n) ⊆ D) (d' : N.chkC an.hr (.ofNat (P.x n)) ps rows ⊆ D) (pk : m.pk = k.pk o P)
    (len : q.length = P.dI + P.dH) (cl : (val o).climb DomainTagNumber.nd (m.cm o) q = an.rt) (mp : (true, k.mkk o P m, birth o P q) ∈ ps)
    (lp : ps.length = P.C) (sh : rows.map Row.shape = Hs.shape) (ok : P.ok (Hs.chk (val o) an.hr (.ofNat (P.x n)) ps rows) = true)
    (lv : liveL o Hs a.st (P.x n) (k.mkk o P m) = true) : (∃ l ∈ a.leaves.take n, m.cm o ∈ l) ∧ ¬ spent m := by
  simp only [testC, append_subset] at d
  obtain ⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩ := d
  obtain ⟨_, rt, ⟨sn, rn, hr⟩, _⟩ := c.spec.anc.opn n an e
  have le := c.spec.anc.le e
  obtain ⟨l, el, g⟩ := cx.nc.climb2 d2 (H.tree n) len (cx.nc.ne (d1 (.head _))) (by
    refine (climb_eq ..).symm.trans (cl.trans (rt.trans ?_))
    rw [map_take, c.root, ← map_take, root_eq]
    exact congrArg (AppendTrees.root _ _ _) (map_congr_left fun _ _ => root_eq ..))
  refine ⟨⟨l, mem_of_getElem? el, g⟩, fun s => ?_⟩
  rw [getElem?_take] at el; split at el
  · obtain ⟨u, mu, su, b⟩ := H.first d1 pk s el g
    unfold liveL at lv; rw [c.spec.n] at lv
    cases st : Hs.step o a.st.hs a.views.length (probe o Hs (k.mkk o P m) (P.x n)) with
    | error => rw [st] at lv; cases lv
    | ok s' =>
      have R := N.once (c.spec.run.snoc (probe_fits cx.ok hN le age room) st) cx.nc d5 fun y my => by
        simp only [acts, shown, flatMap_append, mem_append] at my
        refine my.elim (H.nz y) fun my => ?_
        simp only [probe, dated, flatMap_cons, flatMap_nil, append_nil, mem_cons, not_mem_nil, or_false] at my
        rcases my with rfl | rfl
        · exact let ⟨_, _, t⟩ := nf_tag N d3; cx.nz t
        · exact let ⟨_, _, t⟩ := nf_tag N d4; cx.nz t
      rw [actsT, zipIdx_append, flatMap_append] at R
      exact (pairwise_append.1 R).2.2 u mu _ (.head _) _ (birth o P q) n sn ps rows su ⟨rfl, rfl⟩
        ((birth_eq (p := { idle o P an.rt an.rt with path := q }) cx.ok len).symm ▸ b :) (by simp; omega) rfl
        (by rwa [take_append_of_le_length le]) mp lp (hr ▸ d') ⟨sh, hr ▸ ok⟩
  · cases el
/-- the window test passes for every filed, unspent note -/
theorem ArchOk.liveL (law : Law o P Hs) (c : ArchOk o P Hs a) (cx : Cx o P D) (H : Guard Au N D a.leaves a.views spent used)
    (hN : 0 < P.maxN) (le : n ≤ a.views.length) (age : a.views.length ≤ Hs.exp (P.x n)) (room : a.views.length + 1 < 2 ^ P.dH) {q l}
    (d : testC N.sc a.views k m q (P.x n) ⊆ D) (pk : m.pk = k.pk o P) (ml : l ∈ a.leaves) (g : m.cm o ∈ l) (u : ¬ spent m) :
    liveL o Hs a.st (P.x n) (k.mkk o P m) = true := by
  simp only [testC, append_subset] at d
  obtain ⟨s', e⟩ := law.live c.spec.run (probe_fits (o := o) (mk := k.mkk o P m) cx.ok hN le age room) (by simp [probe, shown, dated])
    fun y my md => by
      simp only [probe, shown, dated, flatMap_cons, flatMap_nil, append_nil, mem_cons, not_mem_nil, or_false] at my
      rcases my with rfl | rfl
      · exact u (H.burn d.1.1.1.1 pk ml g d.1.1.2 md rfl)
      · exact u (H.burn d.1.1.1.1 pk ml g d.1.2 md rfl)
  rw [ChainCircuits.liveL, c.spec.n, e]; rfl
theorem mem_chunk {α : Type} (hC : 0 < P.C) {all : List α} {i} (m : i ∈ all) : ∃ j < P.cells all.length, i ∈ chunk P all j := by
  have := flatten_chunks P ((range (P.cells all.length)).map (chunk P all)) all (by simpa using cells_ge hC _) fun k l e => by
    obtain ⟨_, q, rfl⟩ := Option.map_eq_some_iff.1 (getElem?_map ▸ e)
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 q; simp
  obtain ⟨_, q, r⟩ := mem_flatten.1 (this.symm ▸ m)
  obtain ⟨j, l, rfl⟩ := mem_map.1 q
  exact ⟨j, mem_range.1 l, r⟩
/-- Light prover, sound: if it answers on hostile paths and rows with the window test of the pruned state, the inputs are filed
    under the anchor and unspent; so the archive answers too (version), with the same pack (advice_free) -/
theorem ArchOk.prove_light (c : ArchOk o P Hs a) (cx : Cx o P D) (H : GuardAnchor o P Hs D a.leaves a.views spent)
    (age : a.views.length ≤ Hs.exp (P.x n)) (room : a.views.length + 1 < 2 ^ P.dH) {ks nk x q ck p all f rg sig fee find hist y st}
    (b : Built o P Au ks nk x q ck p all f rg) (pk : ∀ y ∈ q.ins, y.2.pk = (ks y.1).pk o P)
    (e : proveOn o P Hs ⟨find, hist, ChainCircuits.liveL o Hs a.st (P.x n)⟩ a nk p sig fee n = some (y, st))
    (d : ∀ y ∈ q.ins, testC N.sc a.views (ks y.1) y.2 ((find (y.2.cm o)).getD []) (P.x n) ⊆ D)
    (d' : ∀ g w, .own g w ∈ st → witC N.sc (g, w) ⊆ D) : ∀ y ∈ q.ins, (∃ l ∈ a.leaves.take n, y.2.cm o ∈ l) ∧ ¬ spent y.2 := by
  intro u mu
  have hP := cx.ok; have h := b.ok
  obtain ⟨an, ha, e⟩ := Option.bind_eq_some_iff.1 e
  have o1 := (c.spec.anc.opn n an ha).1
  rw [proveWith_eq] at e
  obtain ⟨ws, hw, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨hw, ok⟩ := Option.filter_eq_some_iff.1 hw
  obtain ⟨lv, ok⟩ := Bool.and_eq_true_iff.1 ok
  obtain ⟨i, mi, ei⟩ := mem_map.1 (b.ins.symm.subset (mem_map_of_mem mu))
  obtain ⟨mi, s⟩ := mem_filter.1 mi
  obtain ⟨e1, e2⟩ := Prod.mk.inj ei
  obtain ⟨j, lj, mj⟩ := mem_chunk hP.C.1 mi
  obtain ⟨l, inv⟩ := h.wits_inv hw
  have mw := getElem?_eq_getElem (show j < ws.length by rw [l, h.len]; exact lj)
  obtain ⟨cl, pv, ex, rows, hc, hp, _, hl, _, _, w1⟩ := inv j _ mw
  have r := (vOk_iff o P Hs Au).1 ok j _ mw
  have dc := d' _ _ ((Prod.mk.inj e).2 ▸ mem_map_of_mem ((mem_tabOf o P).2 ⟨j, _, mw, .inl rfl⟩))
  have lw := all_eq_true.1 (Bool.and_eq_true_iff.1 lv).2 _ (mem_of_getElem? mw)
  have hg := h.vpub_g (Hs := Hs) hP hw (P.x an.n) fee (an.word o P) j hl
  rw [w1] at r dc lw
  simp only [R, unlift, Option.bind_some, Option.ite_none_right_eq_some, Bool.and_eq_true, VWit.shape, all_eq_true, beq_iff_eq] at r
  have v := (V_ok hP.on r.1.2).2
  have mp : mkPos o P p.au i (paOf o P find i) ∈ posLs o P p.au (paOf o P find) (chunk P all j) ex := mem_append_left _ (mem_map_of_mem mj)
  have pa : paOf o P find i = (find (u.2.cm o)).getD [] := by rw [paOf, fnd, if_pos s, e1]
  obtain ⟨_, k1, k2⟩ := real_eq hP.on (mkPos_isV (o := o) (au := p.au) (a := i) (paOf o P find i)) cl.rho (.ofNat (P.x an.n))
  have hi : hin o P _ (witOf o P p an find sig rows j cl pv (chunk P all j) ex).1 = psOf o P p.au find (chunk P all j) ex := hist_arg hg rfl
  refine c.clear cx H (by have := h.n; omega) ha age room (ps := psOf o P p.au find (chunk P all j) ex) (rows := rows) (d u mu)
    (fun _ g => dc ?_) (pk u mu) (pa ▸ ?_) (pa ▸ ?_) ?_ (by rw [psOf_length, hl]; have := chunk_le P all j; omega) ?_ (o1 ▸ hi ▸ v.hist) ?_
  · exact mem_append_right _ (mem_append_right _ (by rw [← o1, ← hi] at g; exact g))
  · exact (r.1.1.2.1.2 _ mp).1
  · have := (v.pos (_, _) (by rw [show _ = gL o P Hs p.au _ _ ex from hg]; exact zip_maps .. ▸ mem_append_left _ (mem_map_of_mem mj)) rfl).path
    dsimp only [witOf] at this
    rw [k2, (h.cell j cl pv hc hp).rho.1, mkPos_cm hP.on (h.item i mi), e1] at this
    exact (climb_eq ..).trans (this s)
  · exact (mem_filter.1 (psOf_filter o P .. ▸ mem_map.2 ⟨i, mem_filter.2 ⟨mj, s⟩, by rw [e1, e2]⟩)).1
  · exact r.1.1.2.2
  · have := all_eq_true.1 lw _ mp
    simp only [k1, mkPos_key _ s, e2] at this
    simpa [mkPos, s] using this
variable (law : Law o P Hs) (c : ArchOk o P Hs a) (cx : Cx o P D) (H : Guard Au N D a.leaves a.views spent used)
  (H2 : GuardAnchor o P Hs D a.leaves a.views spent) (hN : 0 < P.maxN) (room : a.views.length + 1 < 2 ^ P.dH)
  (d0 : heldC N.sc k m (P.x a.views.length) ⊆ D)
include c cx H H2 hN room d0
/-- Light scan, sound: under any advice it credits only what the archive credits -/
theorem ArchOk.acceptL_sound {q rows} (d : testC N.sc a.views k m q (P.x a.views.length) ⊆ D)
    (d' : N.chkC (Hs.root o a.st.hs) (.ofNat (P.x a.views.length)) (psOne o P (k.mkk o P m) (birth o P q)) rows ⊆ D)
    (h : acceptL o P Hs a.st k m q rows = true) : accept o P Hs a k m = true := by
  simp only [acceptL, Bool.and_eq_true, beq_iff_eq, c.spec.n] at h
  obtain ⟨⟨⟨⟨⟨pk, len⟩, cl⟩, sh⟩, ok⟩, lv⟩ := h
  obtain ⟨an, e, rt, hr⟩ := c.spec.tip
  rw [c.spec.n] at e
  obtain ⟨⟨l, ml, g⟩, u⟩ := c.clear cx H2 hN e (N.tip _) room d (hr ▸ d') pk len (rt ▸ cl) (.head _)
    (by have := cx.ok.C.1; simp [psOne]; omega) sh (hr ▸ ok) lv
  exact (c.accept_iff cx.ok H d0).2 ⟨pk, ⟨l, mem_of_mem_take ml, g⟩, u⟩
/-- Scan takes advice first and public data on a failure; the verdict does not depend on the disk -/
theorem ArchOk.acceptC {q rows} (d : testC N.sc a.views k m q (P.x a.views.length) ⊆ D)
    (d' : N.chkC (Hs.root o a.st.hs) (.ofNat (P.x a.views.length)) (psOne o P (k.mkk o P m) (birth o P q)) rows ⊆ D) :
    (acceptL o P Hs a.st k m q rows || accept o P Hs a k m) = accept o P Hs a k m := by
  cases h : acceptL o P Hs a.st k m q rows
  · rfl
  · exact (c.acceptL_sound cx H H2 hN room d0 d d' h).symm
omit H2 in
/-- and complete: with the archive's path and rows it credits all of it, under capacity -/
theorem ArchOk.acceptL_complete (h : accept o P Hs a k m = true) (wd : ∀ v ∈ a.views, v.pairs.length ≤ law.wide) :
    ∃ q, a.find o P a.views.length (m.cm o) = some q ∧ (testC N.sc a.views k m q (P.x a.views.length) ⊆ D →
      law.cap (P.x a.views.length) (psOne o P (k.mkk o P m) (birth o P q)) →
      ∃ rows, Hs.build o a.views (psOne o P (k.mkk o P m) (birth o P q)) = some rows ∧ acceptL o P Hs a.st k m q rows = true) := by
  obtain ⟨pk, ⟨l, ml, g⟩, u⟩ := (c.accept_iff cx.ok H d0).1 h
  obtain ⟨an, e, rt, _⟩ := c.spec.tip
  rw [c.spec.n] at e
  have ll : a.leaves.length = a.views.length := by simpa using (congrArg length c.root).symm
  obtain ⟨q, fq⟩ := Option.isSome_iff_exists.1 ((c.find cx.ok e _).2 ⟨l, by rwa [take_of_length_le (by omega)], g⟩)
  obtain ⟨q1, q2, q3⟩ := (c.find cx.ok e _).1 q fq
  refine ⟨q, fq, fun d cap => ?_⟩
  have one : ∀ p ∈ psOne o P (k.mkk o P m) (birth o P q), p.1 = true → p.2 = (k.mkk o P m, birth o P q) := fun p mp t =>
    (mem_cons.1 mp).elim (congrArg Prod.snd) fun r => by rw [eq_of_mem_replicate r] at t; cases t
  obtain ⟨rows, b⟩ := Option.isSome_iff_exists.1 (law.build_some c.spec.run cap
    (fun p mp t w lw => one p mp t ▸ (c.unspent H d0 pk ml g u).1 w (Nat.le_of_lt lw)) wd)
  have ok := law.build_ok c.spec.run (by have := cx.ok.C.1; simp [psOne]; omega) (fun p mp t => one p mp t ▸ q3) b wd
  refine ⟨rows, b, ?_⟩
  simp only [acceptL, Bool.and_eq_true, beq_iff_eq, c.spec.n]
  exact ⟨⟨⟨⟨⟨pk, q1⟩, q2.trans rt⟩, ok.1⟩, ok.2⟩, c.liveL law cx H hN (Nat.le_refl _) (N.tip _) room d pk ml g u⟩
end LedgerRules.ChainCircuits
