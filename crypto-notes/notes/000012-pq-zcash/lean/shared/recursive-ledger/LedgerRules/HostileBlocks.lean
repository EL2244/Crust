import LedgerRules.HostileBlockCheck
/-! The simulation proof with hostile objects: blocks. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.PostAnswers
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {E : Env Term} {g : CoreLeakView.Dial}
  {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {accts : List Acct} {roles : List LedgerRules.Role}
def nodeS (s : CoreLeakView.S) (id tip ep c : Nat) (sg : Nat × Nat × List (List AllowedLeakage.Nm)) (fs hs : List Form) : CoreLeakView.S := { s with
  t.nodes := s.t.nodes ++ [⟨id :: (s.t.node tip).path, ep, c, sg, fs, 0⟩], t.inbox := s.t.inbox ++ (hs.flatMap made).filterMap fun n => n.key.map (·, n, id) }
theorem cls_le (K : SimK w s τ) (q) : ((s.t.nodes.tail.find? q).map (·.cls)).getD w.nodes.length ≤ w.nodes.length := by
  cases q : List.find? _ _ with
  | none => exact Nat.le_refl _
  | some y =>
    obtain ⟨j, l, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_tail (List.mem_of_find?_eq_some q))
    have := (K.node j _ (List.getElem?_eq_getElem (K.len.2.2 ▸ l))).2.2.1
    simp only [CoreLeakView.cls, Tab.node, List.getElem?_eq_getElem l, Option.getD_some] at this; exact Nat.le_of_lt this
theorem post_block {m e tip ep c sg fs hs z ok d n n' st'} {b : Blk Term} (h : Pre g w s accts roles τ m v) (ev : v.ev = e :: w.ev)
    (lo : CoreLeakView.lowerEv g s e = CoreLeakView.put (nodeS s w.nodes.length tip ep c sg fs hs) z .nil ok) (cb : c ≤ w.nodes.length)
    (ob : anc v (CoreLeakView.cls (CoreLeakView.run g v.ev.reverse) w.nodes.length) = anc v w.nodes.length ∨ v.nodes.length = w.nodes.length)
    (t : w.nodes[tip]? = some n) (ap : apply (symOps lt) P (hGap P two Kc) n.st b = .ok st') (n1 : n'.path = w.nodes.length :: n.path) (n2 : n'.chain = b :: n.chain)
    (n3 : n'.st = st') (p : v.plans = w.plans ∧ v.got = w.got ∧ v.bad = w.bad ∧ v.hkeys = w.hkeys) (a1 : v.t = w.t + 1) (a2 : v.taint = w.taint) (a3 : v.packs = w.packs)
    (a4 : v.nodes = w.nodes ++ [n']) (a5 : v.inbox = w.inbox ++ ((List.flatten b).flatMap fun y => madeBy w ((cD lt P two Kc).head y.1)).filterMap
      (fun m => (acctOf (cD lt P two Kc) (symEnv accts roles lt) m.pk).map fun a => (a, m, w.nodes.length))) (vw : v.view = d :: w.view)
    (mb : BG (NM w s) (hs.flatMap made) ((List.flatten b).flatMap fun y => madeBy w ((cD lt P two Kc).head y.1)))
    (sh : Show (symEnv accts roles lt) g w s τ z .nil d) : Post (symEnv accts roles lt) g w s τ v := by
  have K := h.sim.k
  unfold Post; rw [run_cons ev, ← h.eq, lo, nodeS] at ob ⊢; generalize hs' : CoreLeakView.put _ _ _ _ = s' at ob
  have e1 : ∀ a, s'.t.node a = if a = w.nodes.length then ⟨w.nodes.length :: (s.t.node tip).path, ep, c, sg, fs, 0⟩ else s.t.node a :=
    fun a => by subst hs'; simp only [CoreLeakView.put, Tab.emit, Tab.node, get_snoc, K.len.2.2]; split <;> rfl
  have sp : SameP w v s s' := hs' ▸ ⟨⟨p.1, p.2.1⟩, ⟨rfl, rfl, rfl⟩, p.2.2.2, rfl⟩
  have x : Ext w s τ v s' τ := sp.ext (fun i y e => by
    have l := (List.getElem?_eq_some_iff.1 e).1
    exact ⟨by rw [a4, List.getElem?_append_left l]; exact e, by unfold CoreLeakView.ht; rw [e1, if_neg (by omega)]⟩) fun _ _ => id
  have e2 : v.pack? = w.pack? := by funext i; simp only [World.pack?, a3]
  have N := K.node tip n t; have O := N.2.1
  have ac : ∃ y : Anc Term, y.n = n.chain.length + 1 ∧ (ar n').st = st' ∧ (ar n').ancs = (ar n).ancs ++ [y] ∧ (ar n').views.length = (ar n).views.length + 1 := by
    have : ar n' = (ar n).push (symOps lt) P (hGap P two Kc) b := by unfold ar; rw [n2]; rfl
    rw [this]; unfold Arch.push; rw [← O.st.1]; erw [ap]
    exact ⟨_, by rw [← O.st.2, ← O.st.1]; exact apply_n ap, rfl, rfl, by simp⟩
  obtain ⟨y, y1, y2, y3, y4⟩ := ac; have cl : n'.chain.length = n.chain.length + 1 := by rw [n2]; rfl
  have nw : v.nodes[w.nodes.length]? = some n' := by simp [a4]
  have out := congrArg (·.t.out) hs'.symm
  refine ⟨τ, _, .nil, _, sp.sim h.sim.p (hs' ▸ h.sim.p.bad.trans p.2.2.1.symm) (hs' ▸ Nat.le_succ _) (hs' ▸ fun _ => .inl),
    ⟨⟨by rw [a1, K.t.1, ← hs']; rfl, by rw [a2, ← hs']; exact K.t.2⟩, ⟨a3 ▸ K.tau.1, K.tau.2.1, fun t m => by have := K.tau.2.2 t m; omega⟩,
      by subst hs'; simp [CoreLeakView.put, Tab.emit, a3, a4, K.len], fun u m => ?_, fun u z e o => ?_, fun u e => hs' ▸ K.no u (e2 ▸ e), fun i z e => ?_, ?_⟩,
    x, out, hs' ▸ rfl, vw, sh.mono x (gr_same ev a3) h.sim.p, fun n => absurd (congrArg _ a3) n⟩
  · obtain ⟨z, q, r⟩ := K.off u (a2 ▸ m); subst hs'; exact ⟨z, q.mono (gr_same ev a3), r⟩
  · have := K.yes u z (e2 ▸ e) (by subst hs'; exact o); have m := this.2.1.mono x; subst hs'; exact ⟨this.1, m, this.2.2⟩
  · rw [a4, get_snoc] at e; unfold CoreLeakView.cls at ob ⊢; rw [e1] at ob ⊢; split at e <;> rename_i q
    · cases e; rw [if_pos rfl] at ob; rw [if_pos q, q]
      refine ⟨by rw [n1, N.1], ⟨⟨n3.trans y2.symm, by rw [y2, apply_n ap, cl, O.st.1, O.st.2]⟩, ⟨by simp [y3, cl, O.len.1], by rw [y4, cl, O.len.2.1], by simp [n1, cl, O.len.2.2]⟩,
        fun j z e => ?_, fun d a e => ?_⟩, by simp [a4]; omega, ob.resolve_right (by simp [a4])⟩
      · rw [y3, get_snoc] at e; split at e
        · cases e; rw [y1, ← O.len.1]; omega
        · exact O.idx j z e
      · rw [n1] at e; cases d with
        | zero => cases e; exact ⟨by simp [a4], by unfold anc; rw [nw]; rfl⟩
        | succ d =>
          have := (O.mono x).up d a e
          rw [cl, Nat.add_sub_add_right, y3, List.getElem?_append_left (by have := O.len.1; omega)]; exact this
    · rw [if_neg q]; have := K.node i z e; have l := (List.getElem?_eq_some_iff.1 e).1
      exact ⟨this.1, this.2.1.mono x, nodes_le x this.2.2.1, (anc_eq x this.2.2.1).trans (this.2.2.2.trans (anc_eq x l).symm)⟩
  · have : BG (fun (y : Acct × Nt × Nat) (z : Acct × Note Term × Nat) => y.1 = z.1 ∧ NM w s y.2.1 z.2.1) s'.t.inbox v.inbox := by
      subst hs'; rw [a5]; refine BG.app K.box (BG.fmap (R := NM w s) ?_ fun a b r => ?_)
      · exact mb
      · rw [(h.uq.key a b r).1]; cases a.key; exact .nil; exact .cons ⟨rfl, r⟩ .nil
    obtain ⟨l, p, q⟩ := this; exact ⟨l, all2_imp p fun _ _ z => ⟨z.1, x.nm _ _ z.2⟩, q⟩
theorem owed_of (p : SimP E w s) (u : Uq E w s) {ns} {k : Pack Term} (h : BG (NM w s) ns (k.flatMap fun y => madeBy w ((cD lt P two Kc).head y.1))) :
    NB w s (ns.filter fun n => n.key.all (s.t.bad.contains ·.1)) (owed E w (k.map (·.1))) := by
  unfold owed; rw [← List.filter_flatMap]; erw [List.flatMap_map]
  refine h.filter fun n m r => ?_
  have := u.key n m r
  show _ = (w.hkeys.contains m.pk || (acctOf _ E m.pk).any _)
  rw [this.1, this.2, p.bad]; cases n.key <;> simp
def heldF (s : CoreLeakView.S) (fm : List IForm) : List Form := fm.flatMap fun f => (f.plan.map fun r => CoreLeakView.formOf s r f.tag f.fee).toList
/-- the honest forms in a block that the coalition wrote or added to -/
theorem held_ok (p : SimP E w s) (u : Uq E w s) {fm : List IForm} {k : Pack Term} (ac : ∀ f ∈ fm, ∀ r, f.plan = some r → f.fee ≤ (s.t.plan r).q.cap ∧ f.tag + 1 < 2 ^ 64)
    (h : BG (fun (f : IForm) (y : Body Term × Nat × Term) => f.plan = planOf w ((cD lt P two Kc).head y.1).txid ∧ f.fee = ((cD lt P two Kc).head y.1).fee) fm k) :
    HF w s (heldF s fm) ∧ BG (NM w s) ((heldF s fm).flatMap made) (k.flatMap fun y => madeBy w ((cD lt P two Kc).head y.1)) ∧
    ∀ (F : IForm × Nat → Form), (∀ (f : IForm) i, match f.plan with | some r => F (f, i) = CoreLeakView.formOf s r f.tag f.fee | none => (F (f, i)).p.me % 2 = 1) →
      (fm.zipIdx.map F).filter (·.p.me % 2 = 0) = heldF s fm := by
  have cl : ∀ f ∈ fm, ∀ r, f.plan = some r → ∃ x, Cl w r x := fun f m r e => by
    obtain ⟨y, _, q⟩ := h.l f m; obtain ⟨x, a, b⟩ := planOf_some (q.1.symm.trans e); exact ⟨x, cl_id p a b⟩
  refine ⟨fun f m => ?_, ?_, fun F hF => ?_⟩
  · obtain ⟨i, m', q⟩ := List.mem_flatMap.1 m; obtain ⟨r, e, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 q)
    obtain ⟨x, c⟩ := cl i m' r e; exact ⟨r, x, c, .inl ⟨rfl, (ac i m' r e).2, (ac i m' r e).1⟩⟩
  · unfold heldF; rw [List.flatMap_assoc]; refine h.flat fun f y q => ?_
    rw [q.1, q.2]; cases e : planOf w _ with
    | none =>
      refine ⟨[], .nil, .of_eq (List.eq_nil_iff_forall_not_mem.2 fun n z => ?_).symm⟩
      obtain ⟨r, x, a, b, _⟩ := mem_madeBy.1 z
      have := List.findIdx?_eq_none_iff.1 e _ (mem_plans.2 ⟨r, a⟩); simp [b] at this
    | some r =>
      obtain ⟨x, a, id⟩ := planOf_some e; have c := cl_id p a id; have m := u.made r x f.tag ((cD lt P two Kc).head y.1).fee c
      simp only [Option.map_some, Option.toList_some, List.flatMap_singleton]
      refine BG.perm m.1 ((List.perm_ext_iff_of_nodup m.2 (nodup_erase (α := (cD lt P two Kc).Note) _)).2 fun n => ?_)
      refine Iff.trans ⟨fun z => ⟨r, x, a, id, z⟩, fun ⟨r', x', a', b, z⟩ => ?_⟩ mem_madeBy.symm
      obtain rfl := u.as _ _ _ _ c (cl_id p a' b) (.inr (id.trans b.symm)); cases a.symm.trans a'; exact z
  · clear h ac; suffices ∀ j, ((fm.zipIdx j).map F).filter (·.p.me % 2 = 0) = heldF s fm from this 0
    intro j; unfold heldF
    induction fm generalizing j with
    | nil => rfl
    | cons f l ih =>
      have := hF f j; have c := cl f (.head _)
      rw [List.zipIdx_cons, List.map_cons, List.filter_cons, ih fun f m => cl f (.tail _ m), List.flatMap_cons]
      cases e : f.plan with
      | none => rw [e] at this; simp [this]
      | some r => rw [e] at this; obtain ⟨x, c⟩ := c r e; simp [this, CoreLeakView.formOf, (p.yes r x c.1).hd.2.1]
theorem low_mixed (K : SimK w s τ) {tip ep vs hon} {fm : List IForm} (np : (hon && (List.map (fun u => (s.t.pack u).1) vs).all (·.own.isEmpty)) = false)
    (hs : ∀ (F : IForm × Nat → Form), (∀ (f : IForm) i, match f.plan with | some r => F (f, i) = CoreLeakView.formOf s r f.tag f.fee | none => (F (f, i)).p.me % 2 = 1) →
      (fm.zipIdx.map F).filter (·.p.me % 2 = 0) = heldF s fm) : ∃ c sg fs ok, CoreLeakView.lowerEv g s (.block w.nodes.length tip ep vs fm hon true) =
    CoreLeakView.put (nodeS s w.nodes.length tip ep c sg fs (heldF s fm)) (.both (if hon then .block 0 tip ep (vs.map (CoreLeakView.shownPack g s)) else .own 2)
      (.both (.held (heldF s fm)) (CoreLeakView.owed s (heldF s fm)))) .nil ok ∧ c ≤ w.nodes.length := by
  simp only [CoreLeakView.lowerEv, np, Bool.false_eq_true, if_false]
  rw [hs _ fun f i => by cases e : f.plan <;> simp only [e]; omega]
  cases hon <;> exact ⟨_, _, _, _, rfl, cls_le K _⟩
theorem act_forms {a b c d fm e f} (h : actE s (.block a b c d fm e f) = true) : ∀ f ∈ fm, ∀ r, f.plan = some r → f.fee ≤ (s.t.plan r).q.cap ∧ f.tag + 1 < 2 ^ 64 :=
  fun f m r e => by have := List.all_eq_true.1 h f m; simpa [e] using this
theorem act_formsD {a b c d fm e f} (h : actD s (.block a b c d fm e f) = true) : ∀ f ∈ fm, ∀ r, f.plan = some r → f.fee ≤ (s.t.plan r).q.cap ∧ f.tag + 1 < 2 ^ 64 :=
  act_forms (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) h
theorem post_forge {tip b sp} (h : Pre g w s accts roles τ (.forge tip b sp) v) : Post (symEnv accts roles lt) g w s τ v := by
  obtain ⟨_, _, st⟩ := bind_some h.step; obtain ⟨_, _, st⟩ := bind_some st; obtain ⟨ms, rn⟩ := h.reach
  rcases block_ok (run_inv rn) (Option.some.inj st) with ⟨ep, e⟩ | ⟨n, st', ep, fm, n', t, ap, n1, n2, n3, ev, bg, p, a1, a2, a3, a4, a5, vw⟩
  · subst e
    exact post_showA h.sim h.eq rfl rfl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl h.sim.p.bad (fun _ => .inl) (.forgeNo tip b)
  obtain ⟨h1, h2, h3⟩ := held_ok h.sim.p h.uq (act_formsD (act_headD h.eq ev h.pas.1)) bg
  obtain ⟨c, sg, fs, ok, lo, cb⟩ := low_mixed (g := g) (tip := tip) (ep := ep) (vs := []) (hon := false) h.sim.k rfl h3
  exact post_block h ev lo cb h.ob.1 t ap n1 n2 n3 p a1 a2 a3 a4 a5 vw h2 (.forge tip b h1 (owed_of h.sim.p h.uq h2))
theorem post_mine {tip vs} (h : Pre g w s accts roles τ (.mine tip vs) v) : Post (symEnv accts roles lt) g w s τ v := by
  have fail : ∀ ep, v = w.emit (.block 0 tip ep vs [] true false) (.n 0) → Post (symEnv accts roles lt) g w s τ v := fun ep e => by
    have ag := h.ob.2; subst e
    have lo : ∃ z no, CoreLeakView.lowerEv g s (.block 0 tip ep vs [] true false) = CoreLeakView.put? s 4 (.both (.block 0 tip ep (vs.map (CoreLeakView.shownPack g s))) z) no .nil (some (no == 0)) := ⟨_, _, rfl⟩
    obtain ⟨z, no, lo⟩ := lo
    have := agree_last (w := w) (k := some (no == 0)) (r := s.ok) rfl ag rfl (by rw [← h.eq, lo]; unfold CoreLeakView.put?; split <;> rfl)
    exact post_put h.sim h.eq rfl lo ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (by rw [if_neg (by simpa using this)]; exact .no4)
  have st := h.step; simp only [step] at st; obtain ⟨n0, t0, st⟩ := bind_some st; obtain ⟨_, _, st⟩ := bind_some st
  split at st; · exact fail _ (Option.some.inj st).symm
  rename_i ks mk; obtain ⟨ms, rn⟩ := h.reach
  rcases block_ok (run_inv rn) (Option.some.inj st) with ⟨ep, e⟩ | ⟨n, st', ep, fm, n', t, ap, n1, n2, n3, ev, bg, p, a1, a2, a3, a4, a5, vw⟩
  · exact fail ep e
  have K := h.sim.k; have A0 : All2 (fun u k => w.pack? u = some k) vs ks := all2_mapM mk
  rw [fm_mapM _ A0] at vw
  have bp : List.Perm ((cD lt P two Kc).mkBlk n0.chain (ks.map (·.pack))) (ks.map (·.pack)) := List.mergeSort_perm ..
  generalize (cD lt P two Kc).mkBlk n0.chain (ks.map (·.pack)) = bk at *
  cases pu : (vs.map fun u => (s.t.pack u).1).all (·.own.isEmpty)
  · obtain ⟨h1, h2, h3⟩ := held_ok h.sim.p h.uq (act_formsD (act_headD h.eq ev h.pas.1)) bg
    obtain ⟨c, sg, fs, ok, lo, cb⟩ := low_mixed (g := g) (tip := tip) (ep := ep) (hon := true) K pu h3
    have := Show.mixed (E := symEnv accts roles lt) (g := g) (τ := τ) (as := vs.map fun u => ((s.t.pack u).1, CoreLeakView.ents s u)) (bs := ks.map fun k => (k.rel, k.pack)) tip ep
      (all2_maps (all2_imp A0 fun u k e => ?_)) h1 (owed_of h.sim.p h.uq h2) (bk := bk) (by rw [List.map_map]; exact bp)
    · rw [List.map_map, List.map_map] at this
      exact post_block h ev lo cb h.ob.1 t ap n1 n2 n3 p a1 a2 a3 a4 a5 vw h2 this
    · by_cases tn : u ∈ w.taint
      · obtain ⟨z, o, q1, q2, q3⟩ := K.off u tn; cases e.symm.trans o.2; exact .inr ⟨u, _, o, by rw [q1, q2], rfl, q3⟩
      · exact .inl (K.yes _ _ e ((K.t.2 u).1 tn)).2.1
  have A := all2_and (Q := fun u => (s.t.pack u).1.own = []) A0 (by simpa using pu)
  have pm : BG (FM w s) (vs.flatMap (CoreLeakView.ents s)) (ks.map (·.pack)).flatten := BG.flat ⟨_, A, .refl _⟩ fun _ _ e => (K.yes _ _ e.1 e.2).2.1.2.2.2.2
  replace pm := pm.perm bp.symm.flatten
  have fs : (vs.map fun u => (s.t.pack u).1).flatMap (·.forms) = (vs.flatMap (CoreLeakView.ents s)).map (·.1) := by
    rw [List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
    exact congrArg _ (List.map_congr_left fun u m => let ⟨_, _, e⟩ := all2_l A u m; (K.yes _ _ e.1 e.2).2.1.1)
  have hs : ((vs.flatMap (CoreLeakView.ents s)).map (·.1)).filter (·.p.me % 2 = 0) = (vs.flatMap (CoreLeakView.ents s)).map (·.1) := List.filter_eq_self.2 fun f m => by
    obtain ⟨y, u, rfl⟩ := List.mem_map.1 m; obtain ⟨_, _, r, x, _, c, _, f, _⟩ := pm.l y u
    rw [f]; simp [CoreLeakView.formOf, (h.sim.p.yes r x c.1).hd.2.1]
  obtain ⟨c, sg, no, lo, cb⟩ : ∃ c sg no, CoreLeakView.lowerEv g s (.block w.nodes.length tip ep vs fm true true) = CoreLeakView.put? { s with
      t.nodes := s.t.nodes ++ [⟨w.nodes.length :: (s.t.node tip).path, ep, c, sg, (vs.flatMap (CoreLeakView.ents s)).map (·.1), 0⟩],
      t.inbox := s.t.inbox ++ (((vs.flatMap (CoreLeakView.ents s)).map (·.1)).flatMap made).filterMap fun n => n.key.map (·, n, w.nodes.length) } 4
      (.both (.block 0 tip ep (vs.map (CoreLeakView.shownPack g s))) (.both (.held []) (CoreLeakView.owed s ((vs.flatMap (CoreLeakView.ents s)).map (·.1))))) no .nil (some (no == 0)) ∧
      c ≤ w.nodes.length := by
    simp only [CoreLeakView.lowerEv, pu, fs, hs, Bool.and_self, if_true]
    exact ⟨_, _, _, rfl, cls_le K _⟩
  have ag := agree_last (k := some (no == 0)) (r := s.ok) ev h.ob.2 rfl (by rw [← h.eq, lo]; unfold CoreLeakView.put?; split <;> rfl)
  obtain rfl : no = 0 := by simpa using ag
  have := DeliverySim.Show.block (E := symEnv accts roles lt) (g := g) (as := vs.map fun u => ((s.t.pack u).1, CoreLeakView.ents s u)) (bs := ks.map fun k => (k.rel, k.pack)) tip ep
    (all2_maps (all2_imp A fun _ _ e => (K.yes _ _ e.1 e.2).2.1)) (owed_nb h.sim.p h.uq pm) (bk := bk) (by rw [List.map_map]; exact bp)
  rw [List.map_map, List.map_map] at this
  exact post_block h ev lo cb h.ob.1 t ap n1 n2 n3 p a1 a2 a3 a4 a5 vw (by rw [List.flatMap_map]; exact pm.flat fun _ _ => fm_made h.sim.p h.uq) (.carryOver this)
end LedgerRules.Priv.DeliverySim.PostAnswers
