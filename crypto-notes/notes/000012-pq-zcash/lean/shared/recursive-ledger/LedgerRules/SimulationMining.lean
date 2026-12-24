import LedgerRules.SimulationPackMoves
/-! The simulation proof: mining. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {E : Env Term} {g : CoreLeakView.Dial}
  {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {accts roles}
theorem apply_n {Hs} {a b : St Term (Hist.S Hs Term)} {k} (e : apply (symOps lt) P Hs a k = .ok b) : b.n = a.n + 1 := by
  unfold apply at e; simp only [bind, Except.bind] at e; (repeat' split at e) <;> cases e <;> rfl
theorem fm_mapM {α β γ} {f : α → Option β} (k : β → γ) {l r} (h : All2 (fun a b => f a = some b) l r) : l.filterMap (fun a => (f a).map k) = r.map k := by
  induction h with | nil => rfl | cons p _ ih => simp [p, ih]
theorem all2_maps {R : γ → δ → Prop} {f : α → γ} {k : β → δ} {l m} (h : All2 (fun a b => R (f a) (k b)) l m) : All2 R (l.map f) (m.map k) := by
  induction h with | nil => exact .nil | cons p _ ih => exact .cons p ih
/-- the world after an accepted block -/
theorem block_ok {tip b tab held vs G} (i : Inv E w G) (e : addBlock E w tip b tab held vs true = v) :
    (∃ ep, v = w.emit (.block 0 tip ep vs [] true false) (.n 0)) ∨ ∃ n st ep fm n', w.nodes[tip]? = some n ∧
      apply (symOps lt) P (hGap P two Kc) n.st b = .ok st ∧ n'.path = w.nodes.length :: n.path ∧ n'.chain = b :: n.chain ∧ n'.st = st ∧
      v.ev = .block w.nodes.length tip ep vs fm true true :: w.ev ∧ (v.plans = w.plans ∧ v.got = w.got ∧ v.bad = w.bad ∧ v.hkeys = w.hkeys) ∧
      v.t = w.t + 1 ∧ v.taint = w.taint ∧ v.packs = w.packs ∧ v.nodes = w.nodes ++ [n'] ∧
      v.inbox = w.inbox ++ ((List.flatten b).flatMap fun y => madeBy w ((cD lt P two Kc).head y.1)).filterMap
        (fun m => (acctOf (cD lt P two Kc) E m.pk).map fun a => (a, m, w.nodes.length)) ∧
      v.view = .list [.n tip, .list (vs.filterMap fun u => (w.pack? u).map fun k => relW E k.rel), dBlk b, bagN (owed E w ((List.flatten b).map (·.1)))] :: w.view := by
  unfold addBlock at e; split at e
  · exact .inl ⟨_, e.symm⟩
  · rename_i n' tb ss x
    replace x : extend E w tip b tab held = some (n', tb, ss) := by simp only [ite_true] at x; split at x; exact x; cases x
    obtain ⟨n, a, x⟩ := bind_some x; obtain ⟨⟨st, fs, ss'⟩, ap, x⟩ := bind_some x; obtain ⟨tb', -, x⟩ := bind_some x; obtain ⟨_, -, x⟩ := bind_some x
    cases x; obtain ⟨st', ap', q⟩ := Option.map_eq_some_iff.1 ap; cases q
    have ap2 : apply (symOps lt) P (hGap P two Kc) n.st b = .ok st := by revert ap'; cases apply (symOps lt) P (hGap P two Kc) n.st b <;> rintro ⟨⟩; rfl
    obtain ⟨ls, W⟩ := i.node tip n a; have l := (List.getElem?_eq_some_iff.1 a).1
    dsimp only at e
    rw [List.filter_append, List.filter_eq_nil_iff.2 fun y m => by have := W.node_le y m; simp; omega,
      List.filter_eq_self.2 fun y m => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; simp, List.nil_append] at e
    generalize hw : World.nameChg w _ = w1 at e
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ nameChg_eq ..
    subst e
    refine .inr ⟨n, st, _, _, _, a, ap2, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, congrArg (w.inbox ++ ·) ?_, congrArg (· :: w.view) ?_⟩
    · rw [List.filterMap_flatMap, List.flatMap_map]; exact List.flatMap_map ..
    · have oc : ∀ u : World (cD lt P two Kc), u.plans = w.plans ∧ u.hkeys = w.hkeys ∧ u.bad = w.bad → owed E u = owed E w := fun u a => by
        unfold owed madeBy plansOf World.planL hostileKey; rw [a.1, a.2.1, a.2.2]
      rw [oc]; rfl; exact ⟨by simp only [World.name, World.nameS], by simp only [World.name, World.nameS], by simp only [World.name, World.nameS]⟩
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
  rcases block_ok (run_inv rn) (Option.some.inj st) with ⟨ep, e⟩ | ⟨n, st', ep, fm, n', t, ap, n1, n2, n3, ev, p, a1, a2, a3, a4, a5, vw⟩
  · exact fail ep e
  have K := h.sim.k; have A : All2 (fun u k => w.pack? u = some k) vs ks := all2_mapM mk
  have bp : List.Perm ((cD lt P two Kc).mkBlk n0.chain (ks.map (·.pack))) (ks.map (·.pack)) := List.mergeSort_perm ..
  generalize (cD lt P two Kc).mkBlk n0.chain (ks.map (·.pack)) = bk at *
  have pm : BG (FM w s) (vs.flatMap (CoreLeakView.ents s)) (ks.map (·.pack)).flatten := BG.flat ⟨_, A, .refl _⟩ fun _ _ e => (K.yes _ _ e).2.1.2.2.2.2
  replace pm := pm.perm bp.symm.flatten
  have fs : (vs.map fun u => (s.t.pack u).1).flatMap (·.forms) = (vs.flatMap (CoreLeakView.ents s)).map (·.1) := by
    rw [List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
    exact congrArg _ (List.map_congr_left fun u m => let ⟨_, _, e⟩ := all2_l A u m; (K.yes _ _ e).2.1.1)
  have hs : ((vs.flatMap (CoreLeakView.ents s)).map (·.1)).filter (·.p.me % 2 = 0) = (vs.flatMap (CoreLeakView.ents s)).map (·.1) := List.filter_eq_self.2 fun f m => by
    obtain ⟨y, u, rfl⟩ := List.mem_map.1 m; obtain ⟨_, _, r, x, _, c, _, f, _⟩ := pm.l y u
    rw [f]; simp [CoreLeakView.formOf, (h.sim.p.yes r x c.1).hd.2.1]
  have pu : ((vs.map fun u => (s.t.pack u).1).all (·.own.isEmpty)) = true := by simp [K.own]
  obtain ⟨c, sg, no, lo, cb⟩ : ∃ c sg no, CoreLeakView.lowerEv g s (.block w.nodes.length tip ep vs fm true true) = CoreLeakView.put? { s with
      t.nodes := s.t.nodes ++ [⟨w.nodes.length :: (s.t.node tip).path, ep, c, sg, (vs.flatMap (CoreLeakView.ents s)).map (·.1), 0⟩],
      t.inbox := s.t.inbox ++ (((vs.flatMap (CoreLeakView.ents s)).map (·.1)).flatMap made).filterMap fun n => n.key.map (·, n, w.nodes.length) } 4
      (.both (.block 0 tip ep (vs.map (CoreLeakView.shownPack g s))) (.both (.held []) (CoreLeakView.owed s ((vs.flatMap (CoreLeakView.ents s)).map (·.1))))) no .nil (some (no == 0)) ∧
      c ≤ w.nodes.length := by
    simp only [CoreLeakView.lowerEv, pu, fs, hs, Bool.and_self, if_true]
    refine ⟨_, _, _, rfl, ?_⟩
    cases q : List.find? _ _ with
    | none => exact Nat.le_refl _
    | some y =>
      obtain ⟨j, l, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_tail (List.mem_of_find?_eq_some q))
      have := (K.node j _ (List.getElem?_eq_getElem (K.len.2.2 ▸ l))).2.2.1
      simp only [CoreLeakView.cls, Tab.node, List.getElem?_eq_getElem l, Option.getD_some] at this; exact Nat.le_of_lt this
  have ag := agree_last (k := some (no == 0)) (r := s.ok) ev h.ob.2 rfl (by rw [← h.eq, lo]; unfold CoreLeakView.put?; split <;> rfl)
  obtain rfl : no = 0 := by simpa using ag
  have ob := h.ob.1; unfold Obey at ob
  unfold Post; rw [run_cons ev, ← h.eq, lo, CoreLeakView.put?, if_pos rfl] at ob ⊢; generalize hs' : CoreLeakView.put _ _ _ _ = s' at ob
  have e1 : ∀ a, s'.t.node a = if a = w.nodes.length then ⟨w.nodes.length :: (s.t.node tip).path, ep, c, sg, (vs.flatMap (CoreLeakView.ents s)).map (·.1), 0⟩ else s.t.node a :=
    fun a => by subst hs'; simp only [CoreLeakView.put, Tab.emit, Tab.node, get_snoc, K.len.2.2]; split <;> rfl
  have sp : SameP w v s s' := hs' ▸ ⟨⟨p.1, p.2.1⟩, ⟨rfl, rfl, rfl⟩, p.2.2.2, rfl⟩
  have x : Ext w s τ v s' τ := sp.ext (fun i y e => by
    have l := (List.getElem?_eq_some_iff.1 e).1
    exact ⟨by rw [a4, List.getElem?_append_left l]; exact e, by unfold CoreLeakView.ht; rw [e1, if_neg (by omega)]⟩) fun _ _ => id
  have e2 : v.pack? = w.pack? := by funext i; simp only [World.pack?, a3]
  have N := K.node tip n t; have O := N.2.1
  have ac : ∃ y : Anc Term, y.n = n.chain.length + 1 ∧ (ar n').st = st' ∧ (ar n').ancs = (ar n).ancs ++ [y] ∧ (ar n').views.length = (ar n).views.length + 1 := by
    have : ar n' = (ar n).push (symOps lt) P (hGap P two Kc) bk := by unfold ar; rw [n2]; rfl
    rw [this]; unfold Arch.push; rw [← O.st.1]; erw [ap]
    exact ⟨_, by rw [← O.st.2, ← O.st.1]; exact apply_n ap, rfl, rfl, by simp⟩
  obtain ⟨y, y1, y2, y3, y4⟩ := ac; have cl : n'.chain.length = n.chain.length + 1 := by rw [n2]; rfl
  have nw : v.nodes[w.nodes.length]? = some n' := by simp [a4]
  have out := congrArg (·.t.out) hs'.symm
  refine ⟨τ, _, .nil, _, sp.sim h.sim.p (hs' ▸ h.sim.p.bad.trans p.2.2.1.symm) (hs' ▸ Nat.le_succ _) (hs' ▸ fun _ => .inl),
    ⟨⟨by rw [a1, K.t.1, ← hs']; rfl, a2.trans K.t.2⟩, ⟨a3 ▸ K.tau.1, K.tau.2.1, fun t m => by have := K.tau.2.2 t m; omega⟩,
      by subst hs'; simp [CoreLeakView.put, Tab.emit, a3, a4, K.len], hs' ▸ K.own, fun u z e => ?_, fun u e => hs' ▸ K.no u (e2 ▸ e), fun i z e => ?_, ?_⟩,
    x, out, hs' ▸ rfl, vw, Show.mono x h.sim.p ?_, fun n => absurd (congrArg _ a3) n⟩
  · have := K.yes u z (e2 ▸ e); have m := this.2.1.mono x; subst hs'; exact ⟨this.1, m, this.2.2⟩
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
      · rw [List.flatMap_map]; exact pm.flat fun _ _ => fm_made h.sim.p h.uq
      · rw [(h.uq.key a b r).1]; cases a.key; exact .nil; exact .cons ⟨rfl, r⟩ .nil
    obtain ⟨l, p, q⟩ := this; exact ⟨l, all2_imp p fun _ _ z => ⟨z.1, x.nm _ _ z.2⟩, q⟩
  · have := Show.block (E := symEnv accts roles lt) (g := g) (as := vs.map fun u => ((s.t.pack u).1, CoreLeakView.ents s u)) (bs := ks.map fun k => (k.rel, k.pack)) tip ep
      (all2_maps (all2_imp A fun _ _ e => (K.yes _ _ e).2.1)) (owed_nb h.sim.p h.uq pm) (bk := bk) (by rw [List.map_map]; exact bp)
    rw [List.map_map, List.map_map] at this
    rw [fm_mapM _ A]; exact this
end LedgerRules.Priv.DeliverySim
