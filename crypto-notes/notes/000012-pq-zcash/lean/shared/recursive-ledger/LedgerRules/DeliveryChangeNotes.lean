import LedgerRules.DeliveryFormsBodies
/-! Runs with deliveries follow the ledger: change notes, witnessed bodies, recorded names and words, births. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Criterion.DeliveryRuns
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim LedgerRules.Criterion.CoalitionObjects
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc
local notation "All2" => LedgerRules.Priv.All2
local notation "Cl" => LedgerRules.Priv.DeliverySim.Cl
local notation "Built" => LedgerRules.ChainCircuits.Built
open Mine
namespace Cw
variable (c : Cw accts roles g w s τ G)
include c
theorem mem_iff {ns ms d d'} (h : BG (DM w s) ns ms) (k : DM w s d d') : d ∈ ns ↔ d' ∈ ms :=
  ⟨fun m => let ⟨z, a, r⟩ := h.l d m; (Prod.ext (r.1.symm.trans k.1) ((c.wm_iff r.2 k.2).1 rfl) : z = d') ▸ a,
    fun m => let ⟨z, a, r⟩ := h.r d' m; (Prod.ext (r.1.trans k.1.symm) ((c.wm_iff r.2 k.2).2 rfl) : z = d) ▸ a⟩
theorem clash_iff {T y z y' z'} (a : WR w s y z) (b : WR w s y' z') : Clash two T y y' ↔ Clash two T z z' :=
  ⟨fun ⟨d, p, q, r⟩ => let ⟨d', p', k⟩ := all2_l (dated_rel a) d p; ⟨d', p', (mem_iff c (bg_of (dated_rel b)) k).1 q, k.1 ▸ r⟩,
    fun ⟨d', p', q, r⟩ => let ⟨d, p, k⟩ := all2_r (dated_rel a) d' p'; ⟨d, p, (mem_iff c (bg_of (dated_rel b)) k).2 q, k.1 ▸ r⟩⟩
theorem words_bg {L} {B : Pack Term} (h : BG (FM w s) L B) : BG (WR w s) ((L.map (·.1)).flatMap CoreLeakView.words)
    (B.flatMap fun y => y.1.pairs.map fun q => (y.1.x.toNat, q)) := by
  rw [List.flatMap_map]
  refine h.flat fun y e h => ?_
  have b := c.body h
  rw [words_eq]
  exact bg_permL (b.perm.map _) (bg_of (all2_map (all2_imp b.pairs fun _ _ r => ⟨b.num.1.symm, r⟩)))
theorem tags_bg {y e} (h : FM w s y e) : BG (WM w s) (tags y.1) (e.1.cmF :: e.1.pairs.flatMap fun q => [q.1, q.2]) := by
  obtain ⟨_, ⟨m, q, f⟩, pm, pr⟩ := c.body h
  rw [tags_eq, f]
  exact BG.app (l := [_]) (m := [_]) (bg_of (.cons (.cm q) .nil))
    (bg_permL (pm.flatMap_right _) ((bg_of pr).flat fun _ _ r => bg_of (.cons r.1 (.cons r.2 .nil))))
/-- a change note is no output -/
theorem chg_name {y e y' e'} (h : FM w s y e) (h' : FM w s y' e') : ∀ a ∈ y'.1.p.acts, .cm y.1.chg.id ∉ [nm0 y'.1.e a, nm1 y'.1.e a] := by
  intro a ma m
  obtain ⟨_, ⟨_, i, _⟩, _⟩ := (c.body h).chg
  obtain ⟨r, x, _, cl, _, f, _⟩ := h
  obtain ⟨_, _, q⟩ := (c.pok cl.1).chg
  have k : y.1.chg.cls % 4 = 2 := by rw [f]; simp only [CoreLeakView.formOf, CoreLeakView.chgAt, AllowedLeakage.atFee, q, mkNote]; omega
  obtain ⟨_, _, _, u⟩ := all2_l (c.body h').pairs a ((c.body h').perm.mem_iff.2 ma)
  unfold nm0 nm1 at *
  cases sp : a.spend <;> simp [sp] at m u
  obtain ⟨n, _, ⟨_, j, _⟩, e, t⟩ := wm_pad u rfl
  have := (PassiveNames.id_key c.sim.p.ok (PassiveNames.ref_sc c.sim.p.ok i) (PassiveNames.ref_sc c.sim.p.ok j) (m.trans e.symm)).1
  omega
theorem body_nodup {y e T} (h : FM w s y e) (t : y.1.e = T ∨ y.1.e + 1 = T) (p : (CoreLeakView.words y.1).Pairwise fun a b => ¬Clash two T a b) :
    (e.1.cmF :: e.1.pairs.flatMap fun q => [q.1, q.2]).Nodup := by
  refine (bg_pair (S := (· ≠ ·)) (tags_bg c h) Ne.symm fun _ _ _ _ a b => not_congr (c.wm_iff a b)).1 ?_
  rw [words_eq, List.pairwise_map] at p
  rw [tags_eq]
  refine List.pairwise_cons.2 ⟨fun x m e => ?_, List.pairwise_flatMap.2 ⟨fun a _ => ?_, p.imp fun k => nm_clash t k⟩⟩
  · obtain ⟨a, ma, m⟩ := List.mem_flatMap.1 m; exact chg_name c h h a ma (e ▸ m)
  · unfold nm0 nm1; cases a.spend <;> simp
theorem form_ok {y e} (h : FM w s y e) : ((0 < e.1.n.toNat ∧ e.1.n.toNat ≤ P.maxN ∧ e.1.pairs.length = e.1.n.toNat ∧
      e.1.As.length = P.cells e.1.n.toNat) ∧ (e.1.vbal ≤ P.MAX ∨ 0 - e.1.vbal ≤ P.MAX) ∧ e.1.branch = P.branch ∧ e.1.short = true) ∧
    (y.1.p.acts.length + 1 = e.1.leaves.length ∧ y.1.p.me % 2 = 0) ∧
    (toInt e.1.vbal = y.1.p.pub ∧ e.1.coin = y.1.p.ext.coin ∧ e.1.till.toNat = y.1.p.ext.till) ∧
    (e.1.coin % 2 = 0 ∨ ∃ z ∈ w.presses, (z.1 = coinOwner e.1.coin ∧ z.2.txid = e.1.m oo P) ∧ z.2.ext = ⟨e.1.coin, e.1.till.toNat⟩) := by
  have b := c.body h
  have l1 := DeliverySim.all2_len b.pairs; have l0 := b.perm.length_eq
  obtain ⟨r, x, st, cl, tx, f, k, _⟩ := h
  obtain ⟨X, ck, all, fe, B, im, _⟩ := c.built cl
  have l2 := DeliverySim.all2_len im
  have q : y.1.p = (s.t.plan r).q := by rw [f]; rfl
  obtain ⟨_, m2, m3, _, m5, _, _, m8, m9⟩ := (c.sim.p.yes r x cl.1).hd
  have n := B.ok.n
  rw [q] at l0 l1 ⊢
  rw [Body.leaves, k.hd.1, m3, m5, List.length_append, List.length_map]
  refine ⟨⟨⟨by omega, by omega, by omega, by rw [n.1]; exact B.ok.lenAs.trans B.ok.len⟩, B.ok.vbal, B.ok.branch, B.ok.short c.d.ok⟩,
    ⟨by simp only [List.length_singleton]; omega, by omega⟩, ⟨B.hd.1, B.hd.2.2⟩, (m8 ▸ m9).imp_right fun o => ?_⟩
  obtain ⟨_, _, _, po⟩ := c.inv.plan r x cl.1
  obtain ⟨id, t⟩ := Option.isSome_iff_exists.1 tx
  obtain ⟨_, D, pr, _⟩ := po.press id t
  obtain ⟨_, sg, _⟩ := device_some pr.sign
  cases (LedgerRules.ite_some sg).2
  exact ⟨_, pr.press, ⟨o.symm, rfl⟩, rfl⟩
abbrev base := Safe.runB (slot c.dl c.d).sc EE w G ++ (wits w).flatMap (Safe.witC (slot c.dl c.d).sc)
variable (L : BlkFresh accts roles w s)
include L
/-- the witnessed bodies of a chain, each with its form -/
theorem cok2 {a : Nat} {n} (h : w.nodes[a]? = some n) : ∃ Z pl, (∀ X, Safe.COk box (slot c.dl c.d) (SigOk EE w) (c.base ++ X) (DeliverySim.ar n).leaves (DeliverySim.ar n).views Z) ∧
    n.exec = Z.map (Safe.ex oo P HH _ pl) ∧ BG (fun (k : Nat × Form) (z : Safe.WB Term) => FZ accts roles w s k.1 k.2 (Safe.ex oo P HH _ pl z, z.b))
      ((s.t.chain a).flatMap fun k => k.fs.map (k.ep, ·)) Z ∧ ∀ y ∈ (fresh n).zip (CoalitionObjects.bods (n.chain.headD [])), ∃ z ∈ Z, y = (Safe.ex oo P HH _ pl z, z.b) := by
  obtain ⟨ls, W⟩ := c.inv.node a n h
  have e : n.chain = (ls.map Safe.toW).map (·.1) := by rw [W.chain_eq, List.map_map]; rfl
  have co := W.coins
  rw [← List.pairwise_map (f := fun x : Exec _ => x.head) (R := fun x y => x.ext.coin ≠ 0 → x.ext.coin ≠ y.ext.coin), Safe.wch_head W, List.pairwise_map] at co
  have k2 : ∀ X, (wits w).flatMap (Safe.witC (slot c.dl c.d).sc) ⊆ c.base ++ X := fun X _ m => List.mem_append_left _ (List.mem_append_right _ m)
  have H := fun X => Safe.link (cx c.d (c.base ++ X)) (Safe.wch_chain W) (e ▸ fun _ q => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_flatMap.2 ⟨n, W.mem, q⟩))))) (Safe.wch_wd c.d.ok (k2 X) W) co
  obtain ⟨pl, hp⟩ := Safe.wch_pl W
  have ex := Safe.wch_exec (cx c.d _) (k2 []) W hp fun z q => ((H []).body z q).1
  have zp : n.exec.zip (List.flatMap CoalitionObjects.bods n.chain.reverse) = (Safe.mkZ oo P (ls.map Safe.toW)).map fun z => (Safe.ex oo P HH _ pl z, z.b) := by
    rw [ex, e]; erw [← mkZ_b]; exact List.zip_map'
  have ap : ∀ (b : Blk Term) (ch : List (Blk Term)), List.flatMap CoalitionObjects.bods (b :: ch).reverse = List.flatMap CoalitionObjects.bods ch.reverse ++ CoalitionObjects.bods b := fun _ _ => by simp
  have ln : ∀ {ls i n}, Wch EE w ls i n → n.exec.length = (List.flatMap CoalitionObjects.bods n.chain.reverse).length := fun W => by
    induction W with
    | nil => rfl
    | cons _ _ _ _ _ _ _ _ _ _ ih => erw [ap, List.length_append, List.length_append, ih]; exact congrArg _ (List.length_map _)
  refine ⟨_, pl, fun X => by rw [(c.node h).2.1.arch.2.1, (c.node h).2.1.arch.2.2, e]; exact H X, ex, bg_zip (zp ▸ ?_), fun y m => ?_⟩
  · rw [Tab.chain, (c.sim.k.node a n h).1]; clear zp ex hp H co e h
    induction W with
    | nil h => exact BG.app (l' := []) (m' := []) ((L 0 _ h).map (f := ((s.t.node 0).ep, ·)) (g := id) fun _ _ => id) ⟨[], .nil, .nil⟩
    | cons W l1 l2 l3 l4 l5 l6 l7 l8 h ih =>
      have := L _ _ h; rw [(Wch.cons W l1 l2 l3 l4 l5 l6 l7 l8 h).tail.2.2.1] at this
      erw [ap, List.zip_append (ln W)]
      simp only [List.reverse_cons, List.map_append, List.flatMap_append, List.map_cons, List.map_nil, List.flatMap_singleton]
      exact ih.app ((this.map (f := ((s.t.node _).ep, ·)) (g := id) fun _ _ => id).perm (.of_eq (List.map_id _)))
  · refine (List.mem_map.1 (zp ▸ ?_)).imp fun _ q => ⟨q.1, q.2.symm⟩
    have W0 := W
    cases W with
    | nil => cases m
    | cons W => rw [W0.tail.2.2.1] at m; erw [ap, List.zip_append (ln W)]; exact List.mem_append_right _ m
/-- blocks with one subtree root: every change note of one may be a change note of the other -/
theorem sib {a b : Nat} {n m x y r r'} (h : w.nodes[a]? = some n) (h' : w.nodes[b]? = some m) (e : n.chain = x :: r) (e' : m.chain = y :: r')
    (q : root oo DomainTagNumber.nd P.dI (Blk.leaves x) = root oo DomainTagNumber.nd P.dI (Blk.leaves y)) : ((s.t.node a).fs.all fun f => (s.t.node b).fs.any (may f)) = true := by
  obtain ⟨Z, pl, H, _, _, k⟩ := c.cok2 L h; obtain ⟨Z', pl', H', _, _, k'⟩ := c.cok2 L h'
  have B := L a n h; have B' := L b m h'
  obtain ⟨_, W⟩ := c.inv.node b m h'
  have ln : (CoalitionObjects.bods y).length ≤ (fresh m).length := by
    have W0 := W; cases W with | nil => cases e' | cons => cases e'; rw [W0.tail.2.2.1]; exact Nat.le_of_eq (List.length_map _).symm
  rw [e] at B k; rw [e'] at B' k'
  refine List.all_eq_true.2 fun f mf => List.any_eq_true.2 ?_
  obtain ⟨u, mu, _, _, F⟩ := B.l f mf; obtain ⟨z, mz, rfl⟩ := k u mu
  have C := cx (lt := lt) c.d (c.base ++ []); have o := ((H []).body z mz).1
  obtain ⟨t, mt, et⟩ := List.mem_map.1 (List.of_mem_zip mu).2
  have := (root_mem _ _ _ _ ((c.node h).2.1.room c.d.ok c.law.toSound _ (by rw [e]; exact List.mem_map_of_mem (List.mem_reverse.2 (.head _)))) q
    (List.mem_flatMap.2 ⟨t, mt, et ▸ List.mem_append_right _ (.head _)⟩ : z.b.cmF ∈ _)).resolve_left (by rw [(o.chg C).1]; nofun)
  obtain ⟨t', mt', lf⟩ := List.mem_flatMap.1 this
  obtain ⟨u', mu', eu⟩ := List.mem_map.1 (show t'.1 ∈ ((fresh m).zip (CoalitionObjects.bods y)).map Prod.snd by rw [List.map_snd_zip ln]; exact List.mem_map_of_mem mt')
  obtain ⟨f', mf', _, _, F'⟩ := B'.r u' mu'; obtain ⟨z', mz', rfl⟩ := k' u' mu'
  have o' := ((H' []).body z' mz').1
  obtain ⟨j, mj, ej⟩ := o'.leaf C (y := z.b.cmF) ((show z'.b = _ from eu) ▸ lf) ⟨_, (o.chg C).2.1, (o.chg C).1⟩
  have ij := C.cm (o'.made C mj).1 (o.chg C).2.1 (ej.trans (o.chg C).1)
  rcases List.mem_append.1 mj with mj | mj
  · obtain ⟨p, mp, rfl⟩ := List.mem_map.1 mj; obtain ⟨mp, sp⟩ := List.mem_filter.1 mp; obtain ⟨_, _, ap⟩ := o'.ap mp
    obtain ⟨_, _, t⟩ := o.AT C (Nat.sub_lt (o.cells C).1 Nat.one_pos)
    cases ((ap.out C sp).2.2.2.symm.trans ((ap.out C sp).2.1.trans ij.2.1)).trans t
  cases List.mem_singleton.1 mj
  have ec : z'.b.cmF = z.b.cmF := (o'.chg C).1.trans ej
  have vl : ∀ {k m}, NM w s k m → m.cm oo = z.b.cmF → k.v = (z.chg oo P).v.toNat := fun a b => by
    have := Key.H_inj lt (b.trans (o.chg C).1); simp only [List.cons.injEq, and_true] at this
    rw [(c.val a).1, (numInj_sym lt).n this.2.2]
  refine ⟨f', mf', ?_⟩
  simp only [may, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  rcases F.chg _ (.head _) with ⟨p, a1, a2⟩ | ⟨_, a1, a2⟩ <;> rcases F'.chg _ (.head _) with ⟨p', b1, b2⟩ | ⟨_, b1, b2⟩
  · exact ⟨(vl a1 a2).trans (vl b1 (b2.trans ec)).symm, .inl ((c.id_iff a1 b1).2 (Key.cm_inj (a2.trans (b2.trans ec).symm)))⟩
  · exact ⟨(vl a1 a2).trans (by rw [b2, ij.2.2]), (c.par a1).symm.imp (fun q => by rw [q.2, b1, a2]; simp only [ec]) (by omega)⟩
  · exact ⟨a2.trans (vl b1 (b2.trans ec)).symm, (c.par b1).symm.imp (fun q => by rw [q.2, a1, b2]; simp only [ec]) (by omega)⟩
  · exact ⟨by rw [a2, b2, ij.2.2], .inl (by rw [a1, b1]; simp only [ec])⟩
theorem roots_inj (nt : CoalitionObjects.apart s = true) (T : TwI g w s) {ls a n} (W : Wch EE w ls a n) : ∀ {ls' b m}, Wch EE w ls' b m → rts lt P n.chain = rts lt P m.chain → CoreLeakView.cls s a = CoreLeakView.cls s b := by
  induction W with
  | nil => intro _ _ _ W' r; cases W' with | nil => rfl | cons => cases r
  | @cons _ _ _ l _ _ _ _ W l1 _ _ _ _ _ _ _ h ih =>
    intro _ _ _ W' r
    cases W' with
    | nil => cases r
    | @cons _ _ _ l' _ _ _ _ W' l2 _ _ _ _ _ _ _ h' =>
      injection r with r1 r2
      have p := T.par _ (List.getElem?_eq_some_iff.1 h).1 _ (by rw [(c.sim.k.node _ _ h).1, List.getElem?_cons_succ, ← List.head?_eq_getElem?, W.head])
      have p' := T.par _ (List.getElem?_eq_some_iff.1 h').1 _ (by rw [(c.sim.k.node _ _ h').1, List.getElem?_cons_succ, ← List.head?_eq_getElem?, W'.head])
      replace p := p.trans ((ih W' r2).trans p'.symm)
      have q := c.sib L h h' rfl rfl r1; have q' := c.sib L h' h rfl rfl r1.symm
      have la := c.sim.k.len.2.2 ▸ (List.getElem?_eq_some_iff.1 h).1; have lb := c.sim.k.len.2.2 ▸ (List.getElem?_eq_some_iff.1 h').1
      have nt := List.pairwise_iff_getElem.1 (of_decide_eq_true nt)
      clear p' h h'; generalize l.id = x at *; generalize l'.id = y at *
      obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      simp only [List.getElem_tail, List.length_tail] at nt
      simp only [CoreLeakView.cls, Tab.node, List.getElem?_eq_getElem la, List.getElem?_eq_getElem lb, Option.getD_some] at p q q' ⊢
      exact (Nat.lt_trichotomy x y).elim (fun l => nt _ _ (by omega) (by omega) l p q q') (·.elim (fun e => by subst e; rfl) fun l => (nt _ _ (by omega) (by omega) l p.symm q' q).symm)
theorem inj (nt : CoalitionObjects.apart s = true) (T : TwI g w s) : CoalitionObjects.ClsInj w s := fun a b y p q => by
  obtain ⟨n, t, p⟩ := Option.bind_eq_some_iff.1 p; obtain ⟨m, u, q⟩ := Option.bind_eq_some_iff.1 q
  obtain ⟨_, p0, rfl⟩ := Option.map_eq_some_iff.1 p; obtain ⟨_, q0, r⟩ := Option.map_eq_some_iff.1 q
  obtain ⟨_, W⟩ := c.inv.node a n t; obtain ⟨_, W'⟩ := c.inv.node b m u
  exact c.roots_inj L nt T W W' (c.anc_rts (c.node t).2.1 (c.node u).2.1 (congrArg Prod.fst r).symm p0 q0 (congrArg Prod.snd r).symm)
omit L in
theorem key_fun {y e y' e'} (h : FM w s y e) (h' : FM w s y' e') (q : (y.1.e, AllowedLeakage.Nm.cm y.1.chg.id) = (y'.1.e, .cm y'.1.chg.id)) :
    y.1 = y'.1 ∧ e.1 = e'.1 := by
  obtain ⟨m, a, _⟩ := (c.body h).chg; obtain ⟨m', b, _⟩ := (c.body h').chg
  have n := (c.uq.nm _ _ _ _ a b).2 ((c.id_iff a b).1 (AllowedLeakage.Nm.cm.inj (Prod.mk.inj q).2))
  obtain ⟨r, x, st, cl, _, f, p, _⟩ := h; obtain ⟨r', x', st', cl', _, f', p', _⟩ := h'
  rw [f, f'] at n
  obtain ⟨_, _, u⟩ := (c.pok cl.1).chg; obtain ⟨_, _, u'⟩ := (c.pok cl'.1).chg
  have k : (s.t.plan r).q.chg.cls = (s.t.plan r').q.chg.cls := (congrArg AllowedLeakage.Note.cls n :)
  rw [u, u'] at k
  obtain rfl : r = r' := by simp only [mkNote] at k; omega
  cases cl.1.symm.trans cl'.1
  have : y.1.fee = y'.1.fee := by
    have v : (s.t.plan r).q.cap - y.1.fee = (s.t.plan r).q.cap - y'.1.fee := (congrArg AllowedLeakage.Note.v n :)
    have := (c.sim.p.yes r x cl.1).hd.2.2.2.1
    have ⟨_, _, _, _, _, _, _, _⟩ := p; have ⟨_, _, _, _, _, _, _, _⟩ := p'
    omega
  rw [← (Prod.mk.inj q).1, ← this] at p'
  exact ⟨by rw [f, f', (Prod.mk.inj q).1, this], c.uq.body _ _ _ _ _ _ _ _ cl p p'⟩
theorem mem_old {tip i} : i ∈ oldL g s tip ↔ ∃ k ∈ (s.t.chain tip).flatMap fun k => k.fs.map (k.ep, ·), ∃ a ∈ k.2.p.acts,
    i ∈ dated (k.2.e, nm0 k.2.e a, nm1 k.2.e a) ∧ (two = true ∨ i.1 = k.1) := by
  simp only [List.mem_flatMap, words_eq, List.mem_map, mem_files, c.dl.ep.2.2.2.1]
  exact ⟨fun ⟨q, a, _, ⟨f, b, x, d, rfl⟩, e⟩ => ⟨_, ⟨q, a, f, b, rfl⟩, x, d, e⟩, fun ⟨_, ⟨q, a, f, b, rfl⟩, x, d, e⟩ => ⟨q, a, _, ⟨f, b, x, d, rfl⟩, e⟩⟩
/-- a name that the ledger has filed is a word that the window has filed -/
theorem old_fwd {tip : Nat} {n d d'} (t : w.nodes[tip]? = some n) (k : DM w s d d') (m : d ∈ oldL g s tip)
    (pe : ∀ i, d.2 = .cm i ∨ d.2 = .pad i → i % 2 = 0) : d'.2 ∈ ChainCircuits.setOf P two (DeliverySim.ar n).views d'.1 := by
  obtain ⟨Z, pl, H, _, bg, _⟩ := c.cok2 L t
  obtain ⟨f, mf, a, ma, md, fl⟩ := (c.mem_old L).1 m
  obtain ⟨z, mz, ep, F, F'⟩ := bg.l f mf
  suffices ∃ q ∈ z.b.pairs, WM w s (nm0 f.2.e a) q.1 ∧ WM w s (nm1 f.2.e a) q.2 from let ⟨q, mq, r⟩ := this
    (PrunedWindows.mem_setOf P two).2 ⟨(z.t, z.b.x.toNat, q), show _ ∈ actsT _ from (H []).actsT ▸ List.mem_flatMap.2 ⟨z, mz, List.mem_map_of_mem mq⟩, pick_iff.2
      ⟨(mem_iff c (bg_of (dated_rel (z := (z.b.x.toNat, q)) ⟨F'.e, r⟩)) k).1 md, fl.imp_right fun e => k.1.symm.trans (e.trans ep.symm)⟩⟩
  have nm : WM w s (nm0 f.2.e a) d'.2 ∨ WM w s (nm1 f.2.e a) d'.2 := by
    simp only [dated, List.mem_cons, List.not_mem_nil, or_false] at md; rcases md with rfl | rfl; exact .inl k.2; exact .inr k.2
  replace pe : a.spend = false → a.n.id % 2 = 0 := fun sp => pe _ (by
    simp only [dated, nm0, nm1, sp, List.mem_cons, List.not_mem_nil, or_false] at md; rcases md with rfl | rfl; exact .inl rfl; exact .inr rfl)
  unfold nm0 nm1 at nm ⊢
  cases sp : a.spend <;> simp only [sp, Bool.false_eq_true, ite_false, ite_true] at nm ⊢
  · obtain ⟨u, nu, q⟩ := (F'.out a ma sp).resolve_left (by have := pe sp; omega)
    obtain ⟨_, q, e⟩ := List.mem_map.1 q; obtain ⟨j, mj, rfl⟩ := List.mem_map.1 q; obtain ⟨mj, o⟩ := List.mem_filter.1 mj
    have B := ((H []).body z mz).1; obtain ⟨_, _, ap⟩ := B.ap mj; obtain ⟨e0, e1, _, e3⟩ := ap.out (cx c.d _) o
    have ps : j.g.2 = u.psi := e1.trans (List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq (Key.H_inj lt (e0.symm.trans e))))
    refine ⟨j.g, B.aps_pairs (cx c.d _) ▸ List.mem_map_of_mem mj, (show j.g.1 = _ from e) ▸ .cm nu, ps ▸ .pad nu ?_⟩
    obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, q⟩ | ⟨_, _, _, rfl, _, _, _, _, _, _, _, _, q, _⟩⟩ := c.nm_cases nu (by have := pe sp; have := c.par nu; omega)
    · omega
    · cases (e3.symm.trans ps).trans q
  · have ky : ∀ {x y k i j e}, WM w s x y → x = .nf k i j e → k ≠ none := fun h e => by cases h <;> cases e; simp [*]
    obtain ⟨p, kp⟩ := Option.ne_none_iff_exists'.1 (nm.elim (ky · rfl) (ky · rfl))
    obtain ⟨u, q, nu⟩ := (F.sp a ma sp).resolve_left (by rw [kp]; nofun)
    obtain ⟨j, mj, rfl⟩ := List.mem_map.1 q; obtain ⟨mj, o⟩ := List.mem_filter.1 mj
    obtain ⟨B, an⟩ := (H (Safe.openC oo (pak oo box (.seed p.1) p.2) (j.note oo P))).body z mz
    obtain ⟨_, _, ap⟩ := B.ap mj; have sh := ap.shows (cx c.d _) o
    rw [Safe.Fam.mk_of (cx c.d _) (List.subset_append_right ..) ((c.key_pk nu kp).2.trans (c.pk_T ..).symm) o ap.pos (Safe.note_cm o).symm] at sh
    obtain ⟨i, _, li, xi, _⟩ := an _ ap.lt; have := ((c.node t).1.small c.d.ok li).2
    refine ⟨j.g, B.aps_pairs (cx c.d _) ▸ List.mem_map_of_mem mj, ?_⟩
    rw [show j.g.1 = _ from sh.1, show j.g.2 = _ from sh.2, F'.e, ← show uu (z.b.x.toNat + 1) = .ofNat z.b.x.toNat + 1 from UInt64.ofNat_add ..]
    exact ⟨.nf nu kp (by dsimp only; omega), .nf nu kp (by dsimp only; omega)⟩
/-- a word of a valid honest body that the window has filed: the ledger has filed a nullifier of the body, or its coin is used -/
theorem old_back {tip : Nat} {n y e p q d} (t : w.nodes[tip]? = some n) (r : FM w s y e) (mp : some p ∈ w.packs) (ep : e ∈ ents p)
    (bo : BodyOk oo P HH (DeliverySim.ar n).ancs n.chain.length e) (mq : q ∈ e.1.pairs) (md : d ∈ dated (e.1.x.toNat, q)) (m : d.2 ∈ ChainCircuits.setOf P two (DeliverySim.ar n).views d.1) :
    (∃ j ∈ CoreLeakView.words y.1, ∃ i ∈ dated j, i ∈ oldL g s tip) ∨ e.1.coin ≠ 0 ∧ ∃ x ∈ n.exec, x.head.ext.coin = e.1.coin := by
  obtain ⟨Z, pl, H, ex, bg, _⟩ := c.cok2 L t
  replace H := H (Safe.hdC oo e.1.toHd); have C := cx (lt := lt) c.d (c.base ++ Safe.hdC oo e.1.toHd)
  have A := (c.node t).1; have vl := (c.sim.k.node tip n t).2.1.len.2.1
  obtain ⟨B, an⟩ := Safe.wb_ok (Au := box) (N := slot c.dl c.d) (Sg := fun _ => True) (look := LedgerRules.look p.tab) (id := 0) C A.spec.anc (A.spec.n ▸ A.spec.room)
    (fun _ q => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
      ⟨n, List.mem_of_getElem? t, by simp [Safe.chainC, q]⟩))))) A.root bo (let ⟨_, u, _⟩ := bo.known; vl ▸ A.spec.anc.le u) (List.subset_append_right ..) fun f mf => by
      have cv := (c.inv.pack p mp).cov
      obtain ⟨x, mx, rfl⟩ := List.mem_map.1 (cv.1 ▸ List.mem_flatMap.2 ⟨e, ep, mf⟩ : f ∈ p.tab.map Prod.fst)
      have wx := mem_wits.2 (.inr (.inl ⟨p, mp, mx⟩)); obtain ⟨sg, u, _⟩ := c.inv.good x wx
      exact ⟨x.2, cv.2 x mx, Option.isSome_iff_exists.2 ⟨sg, u⟩, fun _ q => List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, wx, q⟩)), fun _ _ _ _ => trivial⟩
  replace H := H.weak (Sg' := fun _ => True) fun _ _ => trivial
  obtain ⟨a, ma, pk⟩ := (PrunedWindows.mem_setOf P two).1 m
  change a ∈ actsT _ at ma; rw [H.actsT] at ma
  obtain ⟨z, mz, m2⟩ := List.mem_flatMap.1 ma; obtain ⟨q', mq', rfl⟩ := List.mem_map.1 m2
  obtain ⟨md', fl⟩ := pick_iff.1 pk
  simp only [dated, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at md md'
  obtain ⟨x, x1, x2⟩ := (H.word_share C B an (H.body z mz).1 (H.body z mz).2 mq mq' (md.imp (·.2) (·.2)) (md'.imp (·.2) (·.2))).resolve_right
    fun v => Safe.no_virt (by rw [c.d.lay.2.2]; rfl) _ _ v.1
  refine (H.root_cases C B an (H.body z mz).1 (H.body z mz).2 x1 x2).imp (fun ⟨u, u1, u2⟩ => ?_) fun k => ⟨k.1, _, ex ▸ List.mem_map_of_mem mz, k.2⟩
  have xe := (c.body r).num.1
  obtain ⟨j, x, _, cl, _, f0, pv, _⟩ := r
  obtain ⟨_, _, _, po⟩ := c.inv.plan j x cl.1
  obtain ⟨_, Dp, ss, sg, _⟩ := po.of_id ((c.sim.p.yes j x cl.1).id.trans (ite_eq_left cl.2))
  obtain ⟨_, _, _, dv⟩ := Safe.signed (N := slot c.dl c.d) C (w := w) (fun _ q => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ q)))) (po.req cl.2) sg
  obtain ⟨_, _, _, ⟨rg, _⟩, _⟩ := Safe.plan_built C c.inv cl.1 cl.2
  obtain ⟨_, _, all, _, bt, im, pm, _⟩ := c.built cl
  have ins := (C.shown B dv pv.hd.1.symm).ins
  erw [rg, bt.ok.acts c.d.ok, ← pv.hd.1] at ins
  erw [Safe.mv_ins, ← ins] at u1
  obtain ⟨i, mi, rfl⟩ := List.mem_map.1 u1; obtain ⟨mi, sp⟩ := List.mem_filter.1 mi
  obtain ⟨a, ma, s1, nm, ky⟩ := all2_r im i mi
  rw [beq_iff_eq.1 sp] at s1; rw [s1] at ky; obtain ⟨k, ky, _⟩ := ky
  obtain ⟨f, mf, e0, F, F'⟩ := bg.r z mz
  obtain ⟨a', ma', s2, nm'⟩ := (F.ins _ u2).resolve_left (by rw [(c.uq.key _ _ nm).1, ky]; nofun)
  refine ⟨_, words_eq _ ▸ List.mem_map_of_mem (show a ∈ _ by rw [f0]; exact pm.mem_iff.1 ma), (d.1, .nf a.n.key (2 * a.n.cls) 0 d.1), ?_,
    (c.mem_old L).2 ⟨f, mf, a', ma', ?_, fl.imp_right (·.trans e0)⟩⟩
  · rcases md with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [dated, nm0, nm1, s1, h, xe]
  · rcases md' with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [dated, nm0, nm1, s2, h, F'.e, (c.uq.nm _ _ _ _ nm' nm).2 rfl]
/-- a delivered note that is a leaf is born in the ledger -/
theorem bk (a : Nat) (n k m) (t : w.nodes[a]? = some n) (q : NM w s k m) (o : k.cls % 4 = 3) (l : ∃ l ∈ (DeliverySim.ar n).leaves, m.cm oo ∈ l) : s.t.born a k ≠ [] := by
  obtain ⟨Z, pl, H, _, bg, _⟩ := c.cok2 L t; obtain ⟨l, ml, l⟩ := l
  replace H := H (Safe.openC oo (pak oo box (.seed 0) 0) m)
  obtain ⟨z, mz, x, mx, e, _⟩ := H.leaf_made (cx c.d _) (List.subset_append_right ..) ml l
  obtain ⟨f, mf, _, _, F⟩ := bg.r z mz
  obtain ⟨i, tg, u⟩ := F.back (x.cm oo, x.v.toNat) ((Safe.ex_reads (cx c.d _) (H.body z mz).1).2 ▸ List.mem_map_of_mem mx)
  obtain rfl : k.id = i := u.elim (fun ⟨_, _, a, b, d⟩ => ((c.id_iff q a).2 (Key.cm_inj (d.trans e)).symm).trans b)
    fun u => ((c.par q).resolve_left fun z => z.2 o).2.trans (by rw [u.2]; simp only [e])
  obtain ⟨y, my, m1⟩ := List.mem_flatMap.1 mf; obtain ⟨f, m2, rfl⟩ := List.mem_map.1 m1
  exact List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨my, List.any_eq_true.2 ⟨f, m2, List.contains_iff_mem.2 tg⟩⟩))
end Cw
end LedgerRules.Criterion.DeliveryRuns
