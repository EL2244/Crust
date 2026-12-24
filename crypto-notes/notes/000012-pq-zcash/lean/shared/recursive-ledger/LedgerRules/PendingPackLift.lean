import LedgerRules.IndexKept
/-! The world-level conditions with objects of the coalition, any value of pend: lift, merge, cut of honest packs. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Criterion.CoalitionObjects
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc
local notation "All2" => LedgerRules.Priv.All2
local notation "Cl" => LedgerRules.Priv.DeliverySim.Cl
local notation "Built" => LedgerRules.ChainCircuits.Built
local macro "steps " h:ident : tactic => `(tactic| (simp only [step] at $h:ident; repeat' first
  | (replace $h := bind_some $h; obtain ⟨_, -, $h:ident⟩ := $h) | split at $h:ident))
theorem runSteps_tab {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w : World c} {Kn held} : ∀ {st : Steps c} {tab tb}, runSteps E w Kn held tab st = some tb →
    ∀ y ∈ tb, y ∈ tab ∨ ∃ x ∈ st, ∀ op ps, x = .via op ps → c.postF op ps = some y.1
  | [], _, _, h, y, m => by cases h; exact .inl m
  | .own .. :: r, _, _, h, y, m => by
    rw [runSteps] at h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    rcases runSteps_tab h y m with (_ | ⟨_, q⟩) | ⟨x, q, k⟩
    · exact .inr ⟨_, .head _, nofun⟩
    · exact .inl q
    · exact .inr ⟨x, .tail _ q, k⟩
  | .via .. :: r, _, _, h, y, m => by
    rw [runSteps] at h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨⟨_, _⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    rcases runSteps_tab h y m with (_ | ⟨_, q⟩) | ⟨x, q, k⟩
    · exact .inr ⟨_, .head _, fun _ _ e => by cases e; exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 (LedgerRules.guard_some.1 g)).1⟩
    · exact .inl q
    · exact .inr ⟨x, .tail _ q, k⟩
/-- request test: a pack that is lifted holds no body (change note and index) on two anchors -/
def once (s : CoreLeakView.S) : Ev → Bool
  | .agg _ _ _ (.lift _) args _ => args.all fun u => (s.t.pack u).2 != 0 || (CoreLeakView.ents s u).all fun y => (CoreLeakView.ents s u).all fun z =>
      y.1.chg.id != z.1.chg.id || y.1.e != z.1.e || y.2 == z.2
  | _ => true
namespace Cw
variable (c : Cw accts roles g w s τ G)
include c
theorem last_cell {y e y' e' a a' j} (f : FM w s y e) (f' : FM w s y' e') (q : e.1.vpub oo P a (e.1.As.length - 1) = e'.1.vpub oo P a' j) :
    y.1.chg.id = y'.1.chg.id ∧ y.1.e = y'.1.e := by
  have ce := c.cells f
  have l : (e.1.As.length - 1 + 1 == e.1.As.length) = true := beq_iff_eq.2 (by omega)
  have l' : (j + 1 == e'.1.As.length) = true := (congrArg VPub.last q).symm.trans l
  have k := congrArg VPub.cmF q
  simp only [Body.vpub, l, l', ite_true] at k
  obtain ⟨m, u, t⟩ := (c.body f).chg; obtain ⟨m', u', t'⟩ := (c.body f').chg
  exact ⟨(c.id_iff u u').2 (Key.cm_inj (t.symm.trans (k.trans t'))), (c.body f).num.1.symm.trans ((congrArg (·.x.toNat) q).trans (c.body f').num.1)⟩
theorem v_aggP (hb : ClsInj w s) (ix : Idx g s) (cl : Clean word w)
    {a tip op args e} (h : step EE w (.agg a tip op args) = some v) (ev0 : v.ev = e :: w.ev) (ac : PostAnswers.actE s e = true) (tw : once s e = true) :
    Vd g s e ∧ Idx g (CoreLeakView.lowerEv g s e) ∧ (Srt w → DeliverySim.Obey g w s v (CoreLeakView.lowerEv g s e) (.agg a tip op args)) := by
  obtain ⟨c0, rfl⟩ : ∃ c, e = .agg w.packs.length a tip op args c := by
    obtain ⟨_, _, st⟩ := bind_some h; obtain ⟨_, _, st⟩ := bind_some st; cases st; exact ⟨_, (List.head_eq_of_cons_eq ev0).symm⟩
  have ow : ∀ u ∈ args, (s.t.pack u).1.own = [] := by simpa [PostAnswers.actE] using ac
  obtain ⟨n, res, hn, ev, vp, fr, rs⟩ := agg_step (by simpa using fun u m => (c.sim.k.t.2 u).2 (ow u m)) h
  cases ev0.symm.trans ev
  have Q := c.sim.k
  have N := Q.node tip n hn
  have vl : (DeliverySim.ar n).views.length = n.chain.length := N.2.1.len.2.1
  have fl : ∀ {l : List Nat} {ks}, All2 (fun u k => w.pack? u = some k ∧ (s.t.pack u).1.own = []) l ks → BG (FM w s) (l.flatMap (CoreLeakView.ents s)) (ks.map (·.pack)).flatten :=
    fun A => BG.flat ⟨_, A, .refl _⟩ fun _ _ => c.pm
  have on : ∀ {l k}, BG (FM w s) l k → (∀ y ∈ l, Ix g s y) → (CoreLeakView.oneAnc l = true ↔ Pack.one k = true) := fun b r => by
    simp only [CoreLeakView.oneAnc, List.all_eq_true, Option.all_eq_true, decide_eq_true_eq, all_head, one_all]
    exact ⟨fun f y p z q => let ⟨_, p, u⟩ := b.r y p; let ⟨_, q, t⟩ := b.r z q; (anc_iff hb u t (r _ p) (r _ q)).1 (f _ p _ q),
      fun f y p z q => let ⟨_, p', u⟩ := b.l y p; let ⟨_, q', t⟩ := b.l z q; (anc_iff hb u t (r _ p) (r _ q)).2 (f _ p' _ q')⟩
  have ixs : (∀ u ∈ args, (s.t.pack u).2 = 0) → ∀ y ∈ args.flatMap (CoreLeakView.ents s), Ix g s y :=
    fun z y m => let ⟨u, p, t⟩ := List.mem_flatMap.1 m; ix u (ow u p) (z u p) y t
  -- the anchor of a lift
  have tg : ∀ {d j}, n.path[d]? = some j → ∃ an, (DeliverySim.ar n).ancs[n.chain.length - d]? = some an ∧
      (CoreLeakView.cls s (CoreLeakView.cls s j) = CoreLeakView.cls s j ∧ CoreLeakView.ht s (CoreLeakView.cls s j) = n.chain.length - d) ∧ CoreLeakView.ht s j = n.chain.length - d ∧
      anc w (CoreLeakView.cls s j) = some (n.chain.length - d, an.word oo P) ∧ ∀ {y z}, anc w y = some z → CoreLeakView.cls s y = y → ((s.t.chain j).any (·.cls = y) = true ↔
        z.1 ≤ n.chain.length - d ∧ ∃ a0, (DeliverySim.ar n).ancs[z.1]? = some a0 ∧ a0.word oo P = z.2) := fun {d j} p => by
    have e := List.getElem?_eq_getElem (show n.chain.length - d < (DeliverySim.ar n).ancs.length by rw [N.2.1.len.1]; omega)
    have u := N.2.1.up d j p
    rw [e] at u
    obtain ⟨ls, wc⟩ := c.inv.node tip n hn
    obtain ⟨m, wm, ec, _⟩ := wc.down p
    have pf : ∀ {ch l r : List (Blk Term)} {st}, l ++ r = ch → Chain oo P HH ch st → (arch oo P HH r).ancs <+: (arch oo P HH ch).ancs :=
      fun e k => by subst e; exact let ⟨_, _, z⟩ := k.suffix; z
    replace pf : (DeliverySim.ar m).ancs <+: (DeliverySim.ar n).ancs := pf (by rw [ec]; exact List.take_append_drop d _) (c.node hn).2.1
    have ln : (DeliverySim.ar m).ancs.length = n.chain.length - d + 1 := by rw [(Q.node j m wm.at).2.1.len.1, ec, List.length_drop]
    refine ⟨_, e, ⟨(rep Q hb u.1).2.1, (rep Q hb u.1).2.2.trans (DeliverySim.PostAnswers.anc_hgt Q u.2).symm⟩, (DeliverySim.PostAnswers.anc_hgt Q u.2).symm, (rep Q hb u.1).1.trans u.2,
      fun q r => (c.on_chain hb wm.at q r).trans ⟨fun ⟨x, r, t⟩ =>
      ⟨Nat.le_of_lt_succ (ln ▸ (List.getElem?_eq_some_iff.1 r).1 :), x, pre_get pf r, t⟩, fun ⟨l, x, r, t⟩ => ⟨x, ?_, t⟩⟩⟩
    obtain ⟨_, z⟩ := pf
    rwa [← z, List.getElem?_append_left (by omega)] at r
  have yes : ∀ z, res = some z → (∀ u ∈ args, (s.t.pack u).2 = 0) ∧ aggB g s tip true op args = true ∧ BG (FM w s) (aggL s tip op args) (ents z) ∧
      (ents z).Pairwise (leE P lt) ∧ ∀ y ∈ aggL s tip op args, Ix g s y := fun z e => by
    obtain ⟨ks, mk, st, tb, ha, gg, _, r1, r2, _⟩ := (rs z).1 e
    obtain ⟨⟨k0, st'⟩, g2, q0⟩ := Option.map_eq_some_iff.1 gg
    obtain rfl : st' = st := (Prod.mk.inj q0).2
    have q := (Prod.mk.inj q0).1
    clear q0 gg
    have A := DeliverySim.PostAnswers.all2_and (all2_mapM mk) ow
    have zero : ∀ u ∈ args, (s.t.pack u).2 = 0 := fun u m => let ⟨_, _, p⟩ := all2_l A u m; (Q.yes _ _ p.1 p.2).1
    have sp : k0.Perm (ents z) := (List.mergeSort_perm _ _).symm.trans (.of_eq q)
    suffices aggB g s tip true op args = true ∧ BG (FM w s) (aggL s tip op args) k0 ∧
        ∀ y ∈ aggL s tip op args, Ix g s y from ⟨zero, this.1, this.2.1.perm sp, (show _ = ents z from q) ▸ sort_leE c.dl.ord k0, this.2.2⟩
    cases op with
    | merge =>
      obtain ⟨o, g2⟩ := LedgerRules.ite_some g2
      cases g2
      refine ⟨?_, fl A, fun y m => let ⟨u, p, t⟩ := List.mem_flatMap.1 m; ix u (ow u p) (zero u p) y t⟩
      cases A with
      | nil => cases ha
      | cons p A => exact Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 o).imp c.dl.cap.2.2.2.2.1.trans (on (fl (.cons p A)) (ixs zero)).2)
    | cut =>
      cases A with
      | nil => cases ha
      | cons p A =>
        cases g2
        refine ⟨rfl, (c.pm p).filter fun y e f => congrArg not ?_, fun y m => ix _ p.2 (zero _ (.head _)) y (List.mem_filter.1 m).1⟩
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        exact ⟨fun ⟨y', u, q⟩ => let ⟨e', u', f'⟩ := (fl A).l y' u; ⟨e', u', DeliverySim.same_iff c.sim.p c.uq f f' ▸ q⟩,
          fun ⟨e', u', q⟩ => let ⟨y', u, f'⟩ := (fl A).r e' u'; ⟨y', u, (DeliverySim.same_iff c.sim.p c.uq f f').trans q⟩⟩
    | lift d =>
      rcases A with _ | @⟨u, k, _, _, p, _ | _⟩ <;> try cases g2
      obtain ⟨an, e0, t1, t2, t3, t4⟩ := tg ha
      replace g2 := bind_some g2; obtain ⟨an', e1, g2⟩ := g2
      replace g2 := bind_some g2; obtain ⟨sts, hs, g2⟩ := g2
      cases g2
      erw [vl] at e1 hs sp ⊢
      cases e0.symm.trans e1
      have mv : ∀ y ∈ CoreLeakView.ents s u, y.2 ≠ CoreLeakView.cls s z.anchor → (s.t.chain z.anchor).any (·.cls = y.2) = true ∧ CoreLeakView.ht s y.2 ≤ n.chain.length - d ∧
          P.x (n.chain.length - d) ≤ P.x (CoreLeakView.ht s y.2) + 1 := fun y my ne => by
        obtain ⟨x, mx, f⟩ := (c.pm p).l y my
        have ⟨_, _, _, _, _, _, _, ay⟩ := f
        have rp := (ix u p.2 (zero u (.head _)) y my).2
        rw [← DeliverySim.PostAnswers.anc_hgt Q ay, t4 ay rp]
        by_cases b : x.2.1 = n.chain.length - d
        · have ce := c.cells f
          have tw' := (Bool.or_eq_true_iff.1 (List.all_eq_true.1 tw u (.head _))).resolve_left (by simp [zero u (.head _)])
          have : Fact.v (x.1.vpub oo P (an.word oo P) (x.1.As.length - 1)) ∈ z.tab.map Prod.fst := restrict_fst r2 ▸
            (facts_iff c.d.ok).2 ⟨_, sp.mem_iff.1 (List.mem_map_of_mem mx), _, (by omega : _ < x.1.As.length), .inl rfl⟩
          obtain ⟨t, mt, et⟩ := List.mem_map.1 this
          have sm : ∀ x' ∈ ents k, ∀ a' j, x.1.vpub oo P (an.word oo P) (x.1.As.length - 1) = x'.1.vpub oo P a' j → x'.2 = x.2 := fun x' m' _ _ q => by
            obtain ⟨y', my', f'⟩ := (c.pm p).r x' m'
            have := c.last_cell f f' q
            exact (anc_iff hb f' f (ix u p.2 (zero u (.head _)) y' my') (ix u p.2 (zero u (.head _)) y my)).1 (Eq.symm (by simpa [this.1, this.2] using List.all_eq_true.1 (List.all_eq_true.1 tw' y my) y' my'))
          rcases runSteps_tab r1 t (restrict_sub r2 t mt) with q | ⟨_, q, o⟩
          · have := List.mem_map_of_mem (f := Prod.fst) q
            rw [List.flatMap_singleton, (c.inv.pack k (pack?_mem p.1)).cov.1, et] at this
            obtain ⟨x', m', _, _, q | q⟩ := (facts_iff c.d.ok).1 this <;> try cases q
            have : an.word oo P = x'.2.2 := congrArg VPub.anc (Fact.v.inj q)
            exact (ne (rp.symm.trans ((hb _ _ _ ay (by rw [t3, this, sm x' m' _ _ (Fact.v.inj q), ← b])).trans t1.1))).elim
          · obtain ⟨_, ml, q⟩ := List.mem_flatten.1 q
            obtain ⟨x', m', g'⟩ := LedgerRules.mapM_mem hs _ ml
            obtain ⟨l, _, rfl⟩ := Option.map_eq_some_iff.1 g'
            obtain ⟨j, _, rfl⟩ := List.mem_map.1 q
            obtain ⟨m', ne'⟩ := List.mem_filter.1 m'
            have o : postF oo P (an.word oo P, l) [.v (x'.1.vpub oo P x'.2.2 j)] = some (.v _) := (o _ _ rfl).trans (congrArg some et)
            rw [postF] at o; split at o
            · rw [sm x' m' (an.word oo P) j (Fact.v.inj (Option.some.inj o)).symm] at ne'
              exact absurd b (bne_iff_ne.1 ne')
            · cases o
        · obtain ⟨_, ml, g'⟩ := mapM_of hs (List.mem_filter.2 ⟨mx, by simpa using b⟩)
          obtain ⟨l, gl, rfl⟩ := Option.map_eq_some_iff.1 g'
          obtain ⟨a0, _, q0, q1, lt', _, un⟩ := lift_valid c.d.ok (c.node hn).1.spec.anc gl
          cases e0.symm.trans q1
          have po : (postF oo P _ _).isSome = true := runSteps_post r1 (List.mem_flatten.2 ⟨_, ml, List.mem_map_of_mem (List.mem_range.2 (c.cells f))⟩)
          rw [postF, un] at po
          split at po
          · exact ⟨⟨Nat.le_of_lt lt', a0, q0, Option.some.inj ‹_›⟩, Nat.le_of_lt lt', lift_idx gl⟩
          · cases po
      have dl := (List.getElem?_eq_some_iff.1 ha).1
      simp only [aggB, aggL, N.1, List.getD_eq_getElem?_getD, show n.path[d]? = _ from ha, Option.getD_some, t2, c.x_eq, Bool.true_or,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter, bne_iff_ne, List.forall_mem_map, (c.node hn).2.2.1]
      refine ⟨⟨by rw [N.2.1.len.2.2] at dl; omega, fun y ⟨m, ne⟩ => ⟨(mv y m ne).1, (mv y m ne).2.2⟩⟩,
        (c.pm p).map fun _ _ ⟨r, x, st, c, i, f, pv, _⟩ => ⟨r, x, st, c, i, f, pv, t3⟩, fun y m => ?_⟩
      refine ⟨Nat.le_trans (ix u p.2 (zero u (.head _)) y m).1 ?_, t1.1⟩
      rw [c.x_eq]; refine P.x_mono ?_
      by_cases ne : y.2 = CoreLeakView.cls s z.anchor
      · rw [ne]; exact Nat.le_refl _
      · exact Nat.le_trans (mv y m ne).2.1 (Nat.le_of_eq t1.2.symm)
  have no : (∀ u ∈ args, (s.t.pack u).2 = 0) → aggB g s tip false op args = true → ∃ z, res = some z := fun zero b => by
    obtain ⟨ks, mk⟩ := Option.isSome_iff_exists.1 (mapM_isSome (g := w.pack?) fun u m => Option.isSome_iff_ne_none.2 fun e => Q.no u e (zero u m))
    have A := DeliverySim.PostAnswers.all2_and (all2_mapM mk) ow
    have hk : ∀ k ∈ ks, some k ∈ w.packs := fun k m => let ⟨_, _, p⟩ := all2_r A k m; pack?_mem p.1
    refine Exists.imp (fun z u => (rs z).2 ⟨ks, mk, u⟩) ?_
    cases op with
    | merge =>
      cases A with
      | nil => cases b
      | cons p A =>
        rw [aggB, c.dl.cap.2.2.2.2.1] at b
        exact c.pick_any cl hk (.inl rfl) (by rw [agg, Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 b).imp_right (on (fl (.cons p A)) (ixs zero)).1)]; rfl)
    | cut =>
      cases A with
      | nil => cases b
      | cons p A => exact c.pick_any cl hk (.inr rfl) rfl
    | lift d =>
      rcases A with _ | ⟨p, _ | _⟩ <;> try cases b
      simp only [aggB, N.1, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, (c.node hn).2.2.1] at b
      obtain ⟨j, ha⟩ : ∃ j, n.path[d]? = some j := ⟨_, List.getElem?_eq_getElem (by rw [N.2.1.len.2.2]; omega)⟩
      obtain ⟨an, e0, t1, t2, t3, t4⟩ := tg ha
      simp only [List.getD_eq_getElem?_getD, ha, Option.getD_some, t2, c.x_eq, List.all_eq_true, List.mem_filter, bne_iff_ne,
        Bool.and_eq_true, decide_eq_true_eq, CoreLeakView.Dial.exp, c.dl.ep.1, c.dl.ep.2.2.1, c.dl.ep.2.2.2.1] at b
      refine c.lift_any cl hn (pack?_mem p.1) ha (by rw [vl]) e0 fun x mx => ?_
      obtain ⟨y, my, _, _, _, _, _, _, _, ay⟩ := (c.pm p).r x mx
      by_cases ne : y.2 = CoreLeakView.cls s j
      · have := Option.some.inj (t3.symm.trans (ne ▸ ay))
        rw [← this]; exact ⟨⟨an, e0, rfl⟩, fun z => (z rfl).elim⟩
      · have p1 := b.1.2 y ⟨my, ne⟩; have p2 := b.2 y ⟨my, ne⟩
        rw [← DeliverySim.PostAnswers.anc_hgt Q ay] at p1 p2; rw [t4 ay (ix _ p.2 (zero _ (.head _)) y my).2] at p1
        have := P.x_lo (n.chain.length - d)
        rw [vl, ← p2.2]
        exact ⟨p1.1.2, fun z => ⟨by omega, p1.2, by omega, p2.1⟩⟩
  have ag := agg_no (g := g) w.packs.length a tip op args res.isSome ow
  have main : (why [(aggB g s tip res.isSome op args, 64)] (args.map fun v => (s.t.pack v).2) == 0) = true ↔ res.isSome = true := by
    simp only [beq_iff_eq, why_zero, List.forall_mem_singleton, List.forall_mem_map, Nat.reduceEqDiff, or_false]
    cases res with
    | none => exact ⟨fun b => (nomatch no b.2 b.1), nofun⟩
    | some z => exact ⟨fun _ => rfl, fun _ => ⟨(yes z rfl).2.1, (yes z rfl).1⟩⟩
  obtain ⟨k, lo⟩ := DeliverySim.PostAnswers.low_agg (g := g) w.packs.length a tip op args res.isSome ow
  refine ⟨vd_of rfl ag main, ?_⟩
  rw [lo] at ag ⊢
  refine ⟨ix.add (Q.len.2.1.trans Q.len.1.symm) fun z => ?_, fun sr z e u mu k' p => ?_⟩
  · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (main.1 ((Option.some.inj (Option.some.inj ag)).symm.trans (beq_iff_eq.2 z)))
    exact (yes y e).2.2.2.2
  · rw [World.pack?, vp, List.getElem?_concat_length] at e
    rw [DeliverySim.PostAnswers.ents_new Q]
    exact c.same_pk hb (c.pm ⟨p, ow u mu⟩) (yes z e).2.2.1 (sr u k' p ((Q.t.2 u).2 (ow u mu))) (yes z e).2.2.2.1 (ix u (ow u mu) (Q.yes _ _ p (ow u mu)).1) (yes z e).2.2.2.2
variable (hb : ClsInj w s) (ix : Idx g s) (cl : Clean word w)
  {m : Move (cD lt P two Kc)} {e : Ev} (h : step (symEnv accts roles lt) w m = some v) (ev : v.ev = e :: w.ev) (ac : PostAnswers.actE s e = true) (tw : once s e = true)
include hb ix cl h ev ac tw
theorem idx_stepP (x : DeliverySim.Ext w s τ v (CoreLeakView.lowerEv g s e) τ') : Idx g (CoreLeakView.lowerEv g s e) := by
  rcases step_pk c.inv h with ⟨_, _, _, _, rfl⟩ | ⟨⟨_, q, k⟩, _⟩
  · exact (c.v_aggP hb ix cl h ev ac tw).2.1
  cases ev.symm.trans q
  have ln := c.sim.k.len.2.1.trans c.sim.k.len.1.symm
  have pp : ∀ (u : CoreLeakView.S) k x n e o, (CoreLeakView.put? u k x n e o).t.packs = u.t.packs ∧ (CoreLeakView.put? u k x n e o).anc = u.anc :=
    fun u k x n e o => by unfold CoreLeakView.put?; split <;> exact ⟨rfl, rfl⟩
  · cases e with
    | prove =>
      obtain ⟨na, a, rfl⟩ := k
      refine ix.add ln fun _ => List.forall_mem_singleton.2 ⟨?_, (rep c.sim.k hb (List.getElem?_eq_some_iff.1 a).1).2.1⟩
      show (_ - (P.lag + 1)) / P.E ≤ _
      erw [(rep c.sim.k hb (List.getElem?_eq_some_iff.1 a).1).2.2]; rw [ (c.node a).2.2.1, c.x_eq, Par.x, Nat.sub_sub, Nat.add_comm 1]; exact Nat.le_refl _
    | agg => cases k
    | absorb _ _ _ b => cases b; exact c.idx_keep ix x (low_step _ _).2.1 ⟨rfl, rfl⟩; exact ix.add (l := []) ln nofun
    | offer => exact ix.add (l := []) ln nofun
    | block _ _ _ _ _ hon ok => cases hon <;> cases ok <;> exact c.idx_keep ix x (low_step _ _).2.1 (by first | exact ⟨rfl, rfl⟩ | exact pp ..)
    | credit => exact c.idx_keep ix x (low_step _ _).2.1 (by simp only [CoreLeakView.lowerEv]; split <;> exact ⟨rfl, rfl⟩)
    | deliver => cases ac
    | _ => exact c.idx_keep ix x (low_step _ _).2.1 (still_fr rfl).2
/-- the verdict of every move but prove and mine -/
theorem v_restP (L : Blks accts roles w s) (B : Box w s) (cap : ∀ p d tip q tape, m = .plan p d tip q tape → q.len ≤ 32768 ∧ q.ext.coin + q.ext.till < 2 ^ 32) :
    (∃ r d t f dp l, m = .prove r d t f dp l) ∨ (∃ t l, m = .mine t l) ∨ Vd g s e := by
  have vo : Vo g w v s → Vd g s e := fun ⟨_, q, k⟩ => by cases ev.symm.trans q; exact k
  cases m with
  | prove => exact .inl ⟨_, _, _, _, _, _, rfl⟩
  | mine => exact .inr (.inl ⟨_, _, rfl⟩)
  | plan => exact .inr (.inr (vo (c.v_plan L B h (cap _ _ _ _ _ rfl))))
  | join => exact .inr (.inr (vo (c.v_join h)))
  | press => exact .inr (.inr (vo (c.v_press h)))
  | ask => exact .inr (.inr (vo (c.v_ask B h)))
  | credit => exact .inr (.inr (vo ((c.v_credit L B h).imp fun _ k => ⟨k.1, k.2.1⟩)))
  | agg => exact .inr (.inr (c.v_aggP hb ix cl h ev ac tw).1)
  | forge =>
    steps h
    rcases PostAnswers.block_ok c.inv (Option.some.inj h) with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, q, _⟩
    · exact .inr (.inr (vo ⟨_, rfl, nofun⟩))
    · exact .inr (.inr (vo ⟨_, q, nofun⟩))
  | serve =>
    replace h := bind_some h; obtain ⟨⟨_, q⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h; exact .inr (.inr (vo ⟨_, rfl, nofun⟩))
  | deliver => obtain ⟨_, _, h⟩ := bind_some h; unchg h w; cases h; exact .inr (.inr (vo ⟨_, rfl, nofun⟩))
  | _ => steps h <;> cases h <;> exact .inr (.inr (vo ⟨_, rfl, nofun⟩))
end Cw
end LedgerRules.Criterion.CoalitionObjects
#print axioms LedgerRules.Criterion.CoalitionObjects.Cw.v_restP
#print axioms LedgerRules.Criterion.CoalitionObjects.Cw.idx_stepP
