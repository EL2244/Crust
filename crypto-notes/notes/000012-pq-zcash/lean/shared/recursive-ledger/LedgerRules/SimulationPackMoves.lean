import LedgerRules.SimulationSendMoves
/-! The simulation proof: moves that make a pack. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {E : Env Term} {g : CoreLeakView.Dial}
  {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {accts roles}
theorem get_snoc {α} (l : List α) (a : α) (i : Nat) : (l ++ [a])[i]? = if i = l.length then some a else l[i]? := by
  split
  · simp [*]
  · rcases Nat.lt_or_ge i l.length with h | h
    · exact List.getElem?_append_left h
    · rw [List.getElem?_eq_none h, List.getElem?_eq_none (by simp; omega)]
theorem ents_new (k : SimK w s τ) (l rel own no z e o) : CoreLeakView.ents (CoreLeakView.put (CoreLeakView.addPack s l rel own no) z e o) w.packs.length = l := by
  have a := k.len.1; have b := k.len.2.1
  simp only [CoreLeakView.ents, CoreLeakView.put, CoreLeakView.addPack, Tab.emit, Tab.pack, List.getD_eq_getElem?_getD, get_snoc, a, b, if_true, Option.getD_some, List.zip_map', List.map_id']
theorem post_pack {e l rel no ok k} (h : Sim E g w s τ) (q : s = CoreLeakView.run g w.ev.reverse) (ev : v.ev = e :: w.ev)
    (hs : CoreLeakView.lowerEv g s e = CoreLeakView.put (CoreLeakView.addPack s l rel [] no) .hid .nil ok) (p : v.plans = w.plans ∧ v.got = w.got ∧ v.bad = w.bad ∧ v.hkeys = w.hkeys)
    (a : v.t = w.t + 1 ∧ v.taint = [] ∧ v.packs = w.packs ++ [k] ∧ v.nodes = w.nodes ∧ v.inbox = w.inbox) (vw : v.view = .nil :: w.view)
    (n : k = none → no ≠ 0) (y : ∀ z, k = some z → no = 0 ∧ (τ ++ [w.t])[rel]? = some z.rel ∧ PM w s l z.pack ∧
      coinsOk z.oks ((cD lt P two Kc).packTxs z.pack) = true) : Post E g w s τ v := by
  have en := ents_new h.k l rel [] no .hid .nil ok
  unfold Post; rw [run_cons ev, ← q, hs]; generalize hs' : CoreLeakView.put _ _ _ _ = s' at en
  have sp : SameP w v s s' := hs' ▸ ⟨⟨p.1, p.2.1⟩, ⟨rfl, rfl, rfl⟩, p.2.2.2, rfl⟩
  have x : Ext w s τ v s' (τ ++ [w.t]) := sp.ext (fun i n e => ⟨a.2.2.2.1 ▸ e, hs' ▸ rfl⟩) fun i t e => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e
  have K := h.k; obtain ⟨a1, a2, a3, a4, a5⟩ := a
  have e1 : ∀ u, s'.t.pack u = if u = w.packs.length then (⟨(l.map (·.2)).headD 0, l.map (·.1), rel, []⟩, no) else s.t.pack u := fun u => by
    subst hs'; simp only [CoreLeakView.put, CoreLeakView.addPack, Tab.emit, Tab.pack, get_snoc, K.len.1]; split <;> rfl
  have e2 : ∀ u, v.pack? u = if u = w.packs.length then k else w.pack? u := fun u => by simp only [World.pack?, a3, get_snoc]; split <;> rfl
  have e3 : ∀ u, u ≠ w.packs.length → CoreLeakView.ents s' u = CoreLeakView.ents s u := fun u c => by
    unfold CoreLeakView.ents; rw [e1, if_neg c]; subst hs'; simp only [CoreLeakView.put, CoreLeakView.addPack, List.getD_eq_getElem?_getD, get_snoc, K.len.2.1, if_neg c]
  have e4 : anc v = anc w := by funext i; simp only [anc, a4]
  refine ⟨_, .hid, .nil, .nil, sp.sim h.p (hs' ▸ h.p.bad.trans p.2.2.1.symm) (hs' ▸ Nat.le_succ _) (hs' ▸ fun _ => .inl),
    ⟨⟨by rw [a1, K.t.1, ← hs']; rfl, a2⟩, ⟨by simp [a3, K.tau.1], List.pairwise_append.2 ⟨K.tau.2.1, by simp, by simpa using K.tau.2.2⟩, fun t m => ?_⟩,
      by subst hs'; simp [CoreLeakView.put, CoreLeakView.addPack, Tab.emit, a3, a4, K.len], fun u => ?_, fun u z e => ?_, fun u e => ?_, fun i n e => ?_, ?_⟩,
    x, hs' ▸ rfl, hs' ▸ rfl, vw, .hid, fun _ => rfl⟩
  · rcases List.mem_append.1 m with m | m
    · have := K.tau.2.2 t m; omega
    · cases List.mem_singleton.1 m; omega
  · rw [e1]; split; rfl; exact K.own u
  · rw [e2] at e; rw [e1]; split at e <;> rename_i c
    · obtain ⟨y1, y2, ⟨_, y3, y4⟩, y5⟩ := y z e; rw [if_pos c, c, en]
      exact ⟨y1, ⟨rfl, rfl, rfl, y2, _, all2_imp y3 fun _ _ => FM.mono x, y4⟩, y5⟩
    · rw [if_neg c, e3 u c]; have := K.yes u z e; exact ⟨this.1, this.2.1.mono x, this.2.2⟩
  · rw [e2] at e; rw [e1]; split at e <;> rename_i c
    · rw [if_pos c]; exact n e
    · rw [if_neg c]; exact K.no u e
  · rw [a4] at e; have := K.node i n e; rw [e4, a4]; subst hs'; exact ⟨this.1, this.2.1.mono x, this.2.2⟩
  · obtain ⟨l, p, q⟩ := K.box; rw [a5]; exact ⟨l, hs' ▸ all2_imp p fun _ _ z => ⟨z.1, hs' ▸ x.nm _ _ z.2⟩, q⟩
theorem tau_new (k : SimK w s τ) : (τ ++ [w.t])[w.packs.length]? = some w.t := by rw [get_snoc, if_pos k.tau.1.symm]
theorem post_serve {a d tip} (h : Pre g w s accts roles τ (.serve a d tip) v) : Post (symEnv accts roles lt) g w s τ v := by
  have st := h.step; simp only [step] at st; obtain ⟨⟨p, q⟩, _, st⟩ := bind_some st; obtain ⟨n, _, st⟩ := bind_some st
  cases q <;> cases st <;> exact post_pack (k := none) h.sim h.eq rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, h.sim.k.t.2, rfl, rfl, rfl⟩ rfl (by simp) nofun
theorem post_prove {r d tip fee dp help} (h : Pre g w s accts roles τ (.prove r d tip fee dp help) v) : Post (symEnv accts roles lt) g w s τ v := by
  have st := h.step; simp only [step] at st
  obtain ⟨n, t, st⟩ := bind_some st; obtain ⟨a, p, st⟩ := bind_some st; obtain ⟨na, ta, st⟩ := bind_some st
  replace st := bind_some st; obtain ⟨_, hlp, st⟩ := st
  generalize hr : (bind (Option.filter _ _) _ : Option (World _ × PackRec _)) = res at st
  have ag := h.ob.2; have fa := h.pas.2
  cases res with
  | none =>
    cases st; have ag := agree_last (w := w) rfl ag rfl (by rw [← h.eq]; rfl)
    exact post_pack (k := none) h.sim h.eq rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, h.sim.k.t.2, rfl, rfl, rfl⟩ rfl (fun _ => by simpa using ag) nofun
  | some z =>
    obtain ⟨x, c, hr⟩ := bind_some hr; obtain ⟨hs, _, hr⟩ := bind_some hr; obtain ⟨⟨k, sp, dk⟩, pv, hr⟩ := bind_some hr
    obtain ⟨tb, _, hr⟩ := bind_some hr; obtain ⟨cl, _, hr⟩ := bind_some hr; cases hr; cases st
    replace ag := agree_last (w := w) rfl ag rfl (by rw [← h.eq]; rfl)
    replace ag := eq_of_beq (Option.some.inj ag)
    rw [Option.filter_eq_some_iff] at c; have m := h.sim.p.yes r x c.1
    obtain ⟨⟨k', sp'⟩, pw, e⟩ := Option.map_eq_some_iff.1 pv; cases e
    obtain ⟨b, y, rfl, a1, a2, _, pr⟩ := prove_out h.sim.k t p (fun _ => x_small h.d.ok fa t) (provable_cap h.sim.p c.1 ((why_zero.1 ag).2 _ (.tail _ (.head _)))) pw
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 c.2; have sg := m.sg; rw [hi] at sg
    have te : tagEpoch _ na = P.x y.1 := by
      unfold anc at a2; rw [ta] at a2; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 a2
      show (_ - (P.lag + 1)) / P.E = (_ - 1 - P.lag) / P.E; congr 1; omega
    refine post_pack h.sim h.eq rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, h.sim.k.t.2, rfl, rfl, rfl⟩ rfl nofun ?_
    rintro _ ⟨⟩
    refine ⟨ag, tau_new h.sim.k, ⟨_, .cons ⟨r, x, sp', ⟨c.1, sg.1⟩, c.2, rfl, te ▸ pr, a1⟩ .nil, .refl _⟩, ?_⟩
    show ((b.toHd.coin % 2 == 0 || List.contains _ (b.toHd.m (symOps lt) P)) && true) = true
    rw [pr.hd.1, m.hd.2.2.2.2.2.2.2.1, ← sg.2.1]
    rcases m.hd.2.2.2.2.2.2.2.2 with o | o <;> simp [o, approval, hi]
theorem same_iff (p : SimP E w s) (u : Uq E w s) {y e y' e'} (a : FM w s y e) (b : FM w s y' e') : CoreLeakView.same y.1 y'.1 = (e'.1 == e.1) := by
  obtain ⟨r, x, st, c, _, f, k, _⟩ := a; obtain ⟨r', x', st', c', _, f', k', _⟩ := b
  rw [Bool.eq_iff_iff, beq_iff_eq]; refine ⟨fun z => ?_, fun z => ?_⟩
  · simp only [CoreLeakView.same, sameForm, samePlan, Bool.and_eq_true, decide_eq_true_eq] at z
    have : y.1.p.f = y'.1.p.f := z.1.1.1.1.1.1.1.1
    rw [f, f'] at this; simp only [CoreLeakView.formOf, (p.yes r x c.1).hd.1, (p.yes r' x' c'.1).hd.1] at this
    obtain rfl : r = r' := by omega
    cases c.1.symm.trans c'.1; rw [z.2, z.1.1.2] at k; exact u.body _ _ _ _ _ _ _ _ c k' k
  · have h1 := k.hd; have h2 := k'.hd; rw [z] at h2
    obtain rfl := u.as _ _ _ _ c c' (.inl (by rw [← h1.1, ← h2.1]))
    have : y'.1 = y.1 := by rw [f, f', ← h1.2.1, ← h1.2.2, ← h2.2.1, ← h2.2.2]
    simp [this, CoreLeakView.same, sameForm, samePlan, sameSet]; exact fun x m => ⟨x, m, rfl, rfl⟩
def aggL (s : CoreLeakView.S) (tip : Nat) : AggOp → List Nat → List (Form × Nat)
  | .lift d, [u] => (CoreLeakView.ents s u).map (·.1, CoreLeakView.cls s ((s.t.node tip).path.getD d 0))
  | .merge, l => l.flatMap (CoreLeakView.ents s)
  | .cut, u :: r => (CoreLeakView.ents s u).filter fun y => !(r.flatMap (CoreLeakView.ents s)).any (CoreLeakView.same y.1 ·.1)
  | _, _ => []
theorem low_agg (o : ∀ u, (s.t.pack u).1.own = []) (u a tip op args c) : ∃ no, CoreLeakView.lowerEv g s (.agg u a tip op args c) =
    CoreLeakView.put (CoreLeakView.addPack s (aggL s tip op args) (((args.find? fun u => CoreLeakView.samePack (CoreLeakView.ents s u) (aggL s tip op args)).map fun u => (s.t.pack u).1.rel).getD u) [] no)
      .hid .nil (some (no == 0)) := by
  have pu : ∀ l : List Nat, (l.map fun _ => ([] : List Int)).all (·.isEmpty) = true ∧ (l.map fun _ => ([] : List Int)).flatten = [] := fun l => by simp
  simp only [CoreLeakView.lowerEv, o, (pu args).1, (pu args).2, Bool.true_or, Bool.true_and, if_true]
  cases op <;> rcases args with _ | ⟨_, _ | ⟨_, r⟩⟩ <;> first | exact ⟨_, rfl⟩ | skip
  simp only [List.map_cons, List.tail_cons, List.flatten_cons, (pu r).2]; exact ⟨_, rfl⟩
theorem all2_mapM {α β} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → All2 (fun a b => f a = some b) l r
  | [], r, h => by cases h; exact .nil
  | a :: l, r, h => by obtain ⟨b, t, p, q, rfl⟩ := mapM_cons_some h; exact .cons p (all2_mapM q)
theorem all2_find {R : α → β → Prop} {p q l m} (h : All2 R l m) (k : ∀ a ∈ l, ∀ b, R a b → p a = q b) : All2 R (l.find? p).toList (m.find? q).toList := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => simp only [List.find?_cons, k _ (.head _) _ r]; split; exact .cons r .nil; exact ih fun a u => k a (.tail _ u)
theorem post_agg {a tip op args} (h : Pre g w s accts roles τ (.agg a tip op args) v) : Post (symEnv accts roles lt) g w s τ v := by
  have st := h.step; simp only [step, h.sim.k.t.2, List.contains_nil, List.any_eq_true, Bool.false_eq_true, and_false, exists_false, if_false] at st
  obtain ⟨n, t, st⟩ := bind_some st; obtain ⟨_, _, st⟩ := bind_some st
  generalize hr : (bind (List.mapM _ args) _ : Option (PackRec _)) = res at st
  have ag := h.ob.2; have ob := h.ob.1; have K := h.sim.k
  obtain ⟨no, lo⟩ := low_agg (g := g) K.own w.packs.length a tip op args res.isSome
  cases st
  replace ag := Option.some.inj (agree_last (w := w) rfl ag rfl (by rw [← h.eq, lo]; rfl))
  refine post_pack h.sim h.eq rfl lo ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (fun e => by simpa [e] using ag) ?_
  rintro z rfl
  replace ob := ob z (by simp [World.pack?, World.emit])
  rw [run_cons (w := w) rfl, ← h.eq, lo, ents_new K] at ob
  obtain ⟨ks, mk, hr⟩ := bind_some hr
  obtain ⟨an, ha, k0, sp', gg, z1, z2, z3⟩ : ∃ an, (∀ d, op = .lift d → n.path[d]? = some an) ∧ ∃ k0 sp, agg (symOps lt) P (ar n) op (ks.map (·.pack)) = some (k0, sp) ∧
      z.pack = Doc.sortOn lt (kS (symOps lt) P) k0 ∧ z.oks = oksIn z.pack ((if op == .merge then ks else ks.take 1).flatMap (·.oks)) ∧ z.rel = ((ks.find? fun x => dPack x.pack == dPack z.pack).map (·.rel)).getD w.t := by
    cases op <;> (obtain ⟨an, ha, hr⟩ := bind_some hr; obtain ⟨⟨k, sp⟩, gg, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr
                  obtain ⟨cl, _, hr⟩ := bind_some hr; cases hr; obtain ⟨⟨k0, sp'⟩, g2, e⟩ := Option.map_eq_some_iff.1 gg; cases e
                  exact ⟨an, fun d e => by cases e <;> exact ha, _, _, g2, rfl, rfl, rfl⟩)
  clear hr
  have A : All2 (fun u k => w.pack? u = some k) args ks := all2_mapM mk
  have pm : ∀ {u k}, w.pack? u = some k → BG (FM w s) (CoreLeakView.ents s u) k.pack := fun e => (K.yes _ _ e).2.1.2.2.2.2
  have fl : ∀ {l : List Nat} {ks}, All2 (fun u k => w.pack? u = some k) l ks → BG (FM w s) (l.flatMap (CoreLeakView.ents s)) (ks.map (·.pack)).flatten :=
    fun A => BG.flat ⟨_, A, .refl _⟩ fun _ _ => pm
  have main : BG (FM w s) (aggL s tip op args) k0 ∧ ∀ y ∈ k0, ∃ k ∈ (if op == .merge then ks else ks.take 1), ∃ y' ∈ (show Pack Term from k.pack), y'.1 = y.1 := by
    cases op with
    | merge =>
      simp only [agg] at gg; split at gg <;> cases gg
      exact ⟨fl A, fun y m => by obtain ⟨l, u, m⟩ := List.mem_flatten.1 m; obtain ⟨k, u', rfl⟩ := List.mem_map.1 u; exact ⟨k, u', y, m, rfl⟩⟩
    | cut =>
      cases A with
      | nil => cases gg
      | cons p A =>
        cases gg
        refine ⟨(pm p).filter fun y e f => congrArg not ?_, fun y m => ⟨_, .head _, y, (List.mem_filter.1 m).1, rfl⟩⟩
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        exact ⟨fun ⟨y', u, q⟩ => let ⟨e', u', f'⟩ := (fl A).l y' u; ⟨e', u', same_iff h.sim.p h.uq f f' ▸ q⟩,
          fun ⟨e', u', q⟩ => let ⟨y', u, f'⟩ := (fl A).r e' u'; ⟨y', u, (same_iff h.sim.p h.uq f f').trans q⟩⟩
    | lift d =>
      rcases A with _ | ⟨p, _ | _⟩ <;> try cases gg
      obtain ⟨y, e, gg⟩ := bind_some gg; obtain ⟨_, _, gg⟩ := bind_some gg; cases gg
      have N := K.node tip n t; have vl : (arch (symOps lt) P (hGap P two Kc) n.chain).views.length = n.chain.length := N.2.1.len.2.1
      rw [vl] at e ⊢; have q := anc_at K t (ha d rfl) e
      refine ⟨?_, fun y m => by obtain ⟨y', u, rfl⟩ := List.mem_map.1 m; exact ⟨_, .head _, y', u, rfl⟩⟩
      simp only [aggL, N.1, List.getD_eq_getElem?_getD, ha d rfl, Option.getD_some]
      exact (pm p).map fun _ _ ⟨r, x, st, c, i, f, pv, _⟩ => ⟨r, x, st, c, i, f, pv, q.2.2.2 ▸ q.1⟩
  have sp : k0.Perm z.pack := z1 ▸ (List.mergeSort_perm _ _).symm
  refine ⟨by simpa using ag, ?_, main.1.perm sp, List.all_eq_true.2 fun b m => ?_⟩
  · have := all2_find A fun u m k e => ob u m k e
    rw [z3]; generalize List.find? _ args = o at this; generalize List.find? _ ks = o' at this
    cases o <;> cases o' <;> cases this
    · exact tau_new K
    · rename_i e _; have := (K.yes _ _ e).2.1.2.2.2.1; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1).trans this
  · have m0 := m; obtain ⟨y, u, rfl⟩ := List.mem_map.1 m; obtain ⟨k, i, y', j, e⟩ := main.2 y (sp.mem_iff.2 u); obtain ⟨u, _, f⟩ := all2_r A k (by split at i; exact i; exact List.mem_of_mem_take i)
    have := List.all_eq_true.1 (K.yes _ _ f).2.2 y'.1 (List.mem_map_of_mem j)
    simp only [Bool.or_eq_true, List.contains_iff_mem, e, z2] at this ⊢
    exact this.imp_right fun z => List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨k, i, z⟩, List.any_eq_true.2 ⟨_, m0, beq_self_eq_true _⟩⟩
end LedgerRules.Priv.DeliverySim
