import LedgerRules.ActiveRunsObey
/-! Active runs with objects of the coalition follow the ledger: join, press, ask, credit, plan; the ledger's credits and mail follow the machine's. -/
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
def Tagged (s : CoreLeakView.S) (b i : Nat) : Prop := ∃ f ∈ (s.t.node b).fs, .cm i ∈ tags f
theorem born_ne {b k} : s.t.born b k ≠ [] ↔ ∃ j ∈ (s.t.node b).path, Tagged s j k.id := by simp [Tab.born, Tab.chain, Tagged]
variable (w s) in
structure Box : Prop where
  cr : (∀ y ∈ s.t.credits, ∃ n m, NM w s n m ∧ n.id = y.2.1 ∧ (y.1, m, y.2.2) ∈ w.credits) ∧
    ∀ z ∈ w.credits, ∃ n, NM w s n z.2.1 ∧ (z.1, n.id, z.2.2) ∈ s.t.credits
  bx : (∀ y ∈ s.t.inbox, ∃ m, NM w s y.2.1 m ∧ (y.1, m, y.2.2) ∈ w.inbox) ∧
    ∀ z ∈ w.inbox, ∃ n, NM w s n z.2.1 ∧ (z.1, n, z.2.2) ∈ s.t.inbox
  tag : ∀ y ∈ s.t.inbox, y.2.2 < s.t.nodes.length ∧ Tagged s y.2.2 y.2.1.id
  born : ∀ y ∈ s.t.credits, y.2.2 < s.t.nodes.length ∧ ∃ j ∈ (s.t.node y.2.2).path, Tagged s j y.2.1
theorem box_start : Box (World.start (cD lt P two Kc)) {} := ⟨⟨nofun, nofun⟩, ⟨nofun, nofun⟩, nofun, nofun⟩
theorem Box.grow (B : Box w s) (x : DeliverySim.Ext w s τ v s' τ') {l l'} (a : v.credits = w.credits ∧ v.inbox = w.inbox ++ l)
    (b : s.t.nodes <+: s'.t.nodes ∧ s'.t.credits = s.t.credits ∧ s'.t.inbox = s.t.inbox ++ l')
    (m : BG (fun (y : Acct × Nt × Nat) (z : Acct × Note Term × Nat) => (y.1 = z.1 ∧ y.2.2 = z.2.2) ∧ NM w s y.2.1 z.2.1) l' l)
    (t : ∀ y ∈ l', y.2.2 < s'.t.nodes.length ∧ Tagged s' y.2.2 y.2.1.id) : Box v s' := by
  have nd : ∀ j < s.t.nodes.length, s'.t.node j = s.t.node j := fun j l => by
    rw [Tab.node, Tab.node, pre_get b.1 (List.getElem?_eq_getElem l), List.getElem?_eq_getElem l]
  have tg : ∀ {j i}, Tagged s j i → Tagged s' j i := fun {j i} ⟨f, m, q⟩ => ⟨f, nd j (Nat.lt_of_not_le fun l => by
    rw [Tab.node, List.getElem?_eq_none l] at m; cases m) ▸ m, q⟩
  have le := b.1.length_le
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [a.1, a.2, b.2.1, b.2.2, List.forall_mem_append, List.mem_append]
  · exact ⟨fun y q => let ⟨n, k, p, u⟩ := B.cr.1 y q; ⟨n, k, x.nm _ _ p, u⟩, fun y q => let ⟨n, p, u⟩ := B.cr.2 y q; ⟨n, x.nm _ _ p, u⟩⟩
  · exact ⟨fun y q => q.elim (fun q => let ⟨k, p, u⟩ := B.bx.1 y q; ⟨k, x.nm _ _ p, List.mem_append_left _ u⟩)
      fun q => let ⟨z, u, e, p⟩ := m.l y q; ⟨_, x.nm _ _ p, List.mem_append_right _ (e.1 ▸ e.2 ▸ u)⟩,
      fun z q => q.elim (fun q => let ⟨k, p, u⟩ := B.bx.2 z q; ⟨k, x.nm _ _ p, .inl u⟩) fun q => let ⟨y, u, e, p⟩ := m.r z q; ⟨_, x.nm _ _ p, .inr (e.1 ▸ e.2 ▸ u)⟩⟩
  · exact fun y q => q.elim (fun q => ⟨Nat.lt_of_lt_of_le (B.tag y q).1 le, tg (B.tag y q).2⟩) (t y)
  · exact fun y q => let ⟨l, j, u, p⟩ := B.born y q; ⟨Nat.lt_of_lt_of_le l le, j, nd _ l ▸ u, tg p⟩
theorem Box.frame (B : Box w s) (x : DeliverySim.Ext w s τ v s' τ') (a : v.credits = w.credits ∧ v.inbox = w.inbox)
    (b : s'.t.nodes = s.t.nodes ∧ s'.t.credits = s.t.credits ∧ s'.t.inbox = s.t.inbox) : Box v s' :=
  B.grow x ⟨a.1, a.2.trans (List.append_nil _).symm⟩ ⟨b.1 ▸ List.prefix_refl _, b.2.1, b.2.2.trans (List.append_nil _).symm⟩ ⟨[], .nil, .nil⟩ nofun
def calm : Ev → Bool | .block _ _ _ _ _ _ true | .credit .. | .deliver .. => false | _ => true
def FrBox (s u : CoreLeakView.S) : Prop := u.t.nodes = s.t.nodes ∧ u.t.credits = s.t.credits ∧ u.t.inbox = s.t.inbox
theorem put_box (u : CoreLeakView.S) (k x n e o) : FrBox u (CoreLeakView.put? u k x n e o) := by unfold CoreLeakView.put?; split <;> exact ⟨rfl, rfl, rfl⟩
theorem low_box {e} (h : calm e = true) : FrBox s (CoreLeakView.lowerEv g s e) := by
  cases e with
  | block _ _ _ _ _ hon ok => cases ok; cases hon; exact ⟨rfl, rfl, rfl⟩; exact put_box ..; cases h
  | prove | agg | offer => exact ⟨rfl, rfl, rfl⟩
  | absorb _ _ _ b => cases b <;> exact ⟨rfl, rfl, rfl⟩
  | credit | deliver => cases h
  | _ => exact (still_fr rfl).1
local macro "steps " h:ident : tactic => `(tactic| (simp only [step] at $h:ident; repeat' first
  | (replace $h := bind_some $h; obtain ⟨_, -, $h:ident⟩ := $h) | split at $h:ident))
theorem step_box {E m} (h : step E w m = some v) : (∃ tip b tab held vs hon, addBlock E w tip b tab held vs hon = v ∧
      (hon = true → ∃ ks, vs.mapM w.pack? = some ks ∧ List.Perm b (ks.map (·.pack)))) ∨ (∃ a i d t, m = .credit a i d t) ∨
    ∃ e, v.ev = e :: w.ev ∧ ((∃ a n t, e = .deliver a n t) ∨ calm e = true ∧ v.credits = w.credits ∧ v.inbox = w.inbox) := by
  cases m with
  | plan | join =>
    steps h <;> cases h <;> refine .inr (.inr ?_) <;> try exact ⟨_, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
    all_goals
      generalize hw : List.foldl _ _ _ = w1
      obtain ⟨ns, rfl⟩ := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
      exact ⟨_, rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  | prove =>
    simp only [step] at h
    obtain ⟨n, t, h⟩ := bind_some h; obtain ⟨a, p, h⟩ := bind_some h; obtain ⟨na, ta, h⟩ := bind_some h
    replace h := bind_some h; obtain ⟨_, hlp, h⟩ := h
    generalize hr : (bind (Option.filter _ _) _ : Option (World _ × PackRec _)) = res at h
    cases res with
    | none => cases h; exact .inr (.inr ⟨_, rfl, .inr ⟨rfl, rfl, rfl⟩⟩)
    | some z =>
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨⟨_, _, _⟩, _, hr⟩ := bind_some hr
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; cases hr; cases h
      exact .inr (.inr ⟨_, rfl, .inr ⟨rfl, rfl, rfl⟩⟩)
  | agg => obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; cases h; exact .inr (.inr ⟨_, rfl, .inr ⟨rfl, rfl, rfl⟩⟩)
  | serve =>
    replace h := bind_some h; obtain ⟨⟨_, q⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h; exact .inr (.inr ⟨_, rfl, .inr ⟨rfl, rfl, rfl⟩⟩)
  | mine =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    split at h <;> cases h
    · exact .inr (.inr ⟨_, rfl, .inr ⟨rfl, rfl, rfl⟩⟩)
    · exact .inl ⟨_, _, _, _, _, _, rfl, fun _ => ⟨_, ‹_›, List.mergeSort_perm ..⟩⟩
  | forge => steps h; cases h; exact .inl ⟨_, _, _, _, _, _, rfl, nofun⟩
  | credit => exact .inr (.inl ⟨_, _, _, _, rfl⟩)
  | deliver _ x => steps h; cases h; obtain ⟨_, q⟩ := chg_names w [sv x]; rw [q]; exact .inr (.inr ⟨_, rfl, .inl ⟨_, _, _, rfl⟩⟩)
  | _ => steps h <;> cases h <;> exact .inr (.inr ⟨_, rfl, .inr ⟨rfl, rfl, rfl⟩⟩)
variable (g w s v) in
/-- the ledger's verdict on the move is the design's -/
def Vo : Prop := ∃ e, v.ev = e :: w.ev ∧ Vd g s e
namespace Cw
variable (c : Cw accts roles g w s τ G)
include c
theorem nm_of {i m} (e : noteAt w i = some m) : NM w s (CoreLeakView.ref s i).1 m ∧ (CoreLeakView.ref s i).2 = true :=
  have r := (c.sim.p.ref i).trans (by rw [e]; rfl); ⟨⟨i, Prod.ext rfl r, e⟩, r⟩
theorem key_of {n m a} (h : NM w s n m) (ma : a ∈ accts) (e : m.pk = pkT a.1 a.2) : n.key = some a := by
  cases k : n.key with
  | none => exact absurd (beq_iff_eq.2 ((c.pk_T ..).trans e.symm)) (List.find?_eq_none.1 ((c.uq.key n m h).1.trans k) a ma)
  | some b => rw [Key.pk_inj (lt := lt) (P := {}) (a := b) (b := a) ((c.key_pk h k).2.symm.trans e)]
theorem accept_iff {a : Acct} {ch m dk bx} : ((cD lt P two Kc).accept (keys _ EE a.1) dk ch bx (a, m)).1 = true ↔ (m.pk = pkT a.1 a.2 ∧
    ∃ l ∈ (arch oo P HH ch).leaves, m.cm oo ∈ l) ∧ (arch oo P HH ch).live oo P HH (mkA lt P a m) = true := by
  show accept oo P HH _ (pak oo box (.seed a.1) a.2) m = true ↔ _
  simp only [accept, c.d.ok.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, c.pk_T, List.any_eq_true, List.contains_iff_mem]
theorem v_press {r rc} (h : step EE w (.press r rc) = some v) : Vo g w v s := by
  replace h := (ite_none h).2
  have k := fun b => (beq_iff_eq.trans (cl_iff c.sim.p r)).trans (c := b)
  split at h
  · cases h
    exact ⟨_, rfl, (vd_of rfl (put?_ok ..) (k _ ⟨fun ⟨x, q⟩ => (nomatch (cl_filter.2 q).symm.trans ‹_ = none›), nofun⟩))⟩
  · have cl := cl_filter.1 ‹_›
    dsimp only at h
    split at h <;> cases h
    · obtain ⟨_, _, _, _, B, _⟩ := c.built cl
      exact nomatch (B.sign (chk := fun _ => SReq.plain) c.d.ok rfl).symm.trans (Option.map_eq_none_iff.1 ‹_›)
    · exact ⟨_, rfl, (vd_of rfl (put?_ok ..) (k _ ⟨fun _ => rfl, fun _ => ⟨_, cl⟩⟩))⟩
theorem v_join {r hon hos ord} (h : step EE w (.join r hon hos ord) = some v) : Vo g w v s := by
  replace h := bind_some h; obtain ⟨_, u, h⟩ := h
  have u := LedgerRules.guard_some.1 u
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at u
  have jo := u.1.1.2
  simp only [joinOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, List.contains_eq_mem,
    decide_eq_true_eq, beq_iff_eq, List.length_eq_zero_iff, List.isEmpty_iff] at jo
  obtain ⟨rfl, rfl⟩ := jo.1.1.2.resolve_left nofun
  dsimp only at h
  generalize hy : (w.plan? r >>= _ : Option (PlanRec (cD lt P two Kc))) = y at h
  generalize hw : List.foldl _ w _ = w1 at h
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ w
  cases h
  refine ⟨_, rfl, (vd_of rfl rfl ?_)⟩
  subst hy
  cases hx : w.plan? r with
  | none => exact ⟨fun e => (c.sim.p.no r hx (beq_iff_eq.1 e)).elim, nofun⟩
  | some x =>
    refine ⟨fun _ => ?_, fun _ => beq_iff_eq.2 (c.sim.p.yes r x hx).st.1⟩
    obtain ⟨b, hb, rfl, po⟩ := c.inv.plan r x hx
    cases po.opn (Bool.eq_false_iff.2 fun cl => by
      obtain ⟨e, a, d⟩ := po.ev cl
      have := u.2 e a
      cases e <;> simp_all [Ev.joins])
    obtain ⟨_, _, _, _, _, pt⟩ := (c.inv.born b hb).made
    obtain ⟨d, a, _, _, jn⟩ := part_inv (E := EE) pt
    obtain ⟨l, cl⟩ := draft_close (Au := box) (low := fun _ => 0) c.d.ok a
    have ac : LedgerRules.acts w [b.r] = d.acts.length := (c.inv.born b hb).acts.trans l.symm
    obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 (cl (if ord.isEmpty then List.range (LedgerRules.acts w [b.r]) else ord) (by
      split
      · rw [ac]
      · have : ord.length = d.acts.length := by rcases jo.1.1.1.2 with (a | a) | a <;> simp_all
        exact ((List.subperm_of_subset List.nodup_range fun j m => jo.1.1.1.1 j (this ▸ List.mem_range.1 m)).perm_of_length_le
          (by simp [this])).symm))
    show Option.isSome (Option.bind (Core.join _ b.x.plan [] _) _) = true
    rw [jn, e]; rfl
theorem spent (L : Blks accts roles w s) {a : Nat} {n k m p} (h : w.nodes[a]? = some n) (q : NM w s k m) (e : k.key = some p) (b : s.t.born a k ≠ []) :
    CoreLeakView.spent s a k = !(DeliverySim.ar n).live oo P HH (mkA lt P p m) := by
  cases z : CoreLeakView.spent s a k
  · rw [(c.node h).1.live.2 fun y my => c.free L h q e (c.born L h q b).1 z _ (y.1, y.2.1) (List.mem_flatMap.2 ⟨y, my, .head _⟩)]; rfl
  · rw [c.dead L h q e z]; rfl
section
variable (B : Box w s)
include B
theorem credited {a n p i} (h : w.nodes[a]? = some n) :
    s.t.credited a p (CoreLeakView.ref s i) = ((noteAt w i).filter (LedgerRules.credited w n p)).isSome := by
  have r := c.sim.p.ref i
  unfold Tab.credited
  cases e : noteAt w i with
  | none => rw [r, e]; rfl
  | some m =>
    have q : NM w s (CoreLeakView.ref s i).1 m := ⟨i, Prod.ext rfl (by rw [r, e]; rfl), e⟩
    rw [r, e, (c.sim.k.node a n h).1, Bool.eq_iff_iff]
    simp only [Option.isSome_some, Bool.true_and, Option.filter_some, LedgerRules.credited, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, Option.isSome_ite]
    exact ⟨fun ⟨y, my, ⟨a, b⟩, d⟩ => let ⟨_, _, t, u, z⟩ := B.cr.1 y my; ⟨_, z, ⟨a, (c.id_iff t q).1 (u.trans b)⟩, d⟩,
      fun ⟨y, my, ⟨a, b⟩, d⟩ => let ⟨_, t, z⟩ := B.cr.2 y my; ⟨_, z, ⟨a, (c.id_iff t q).2 b⟩, d⟩⟩
/-- a credited note is keyed and born on the branch -/
theorem cred {tip : Nat} {n a k m} (hn : w.nodes[tip]? = some n) (q : NM w s k m) (h : LedgerRules.credited w n a m = true) :
    k.key = some a ∧ s.t.born tip k ≠ [] := by
  obtain ⟨j, p, my⟩ := credited_iff.1 h
  obtain ⟨ma, n', _, _, h', _, ac, _⟩ := c.inv.credit _ my
  obtain ⟨_, z, u⟩ := B.cr.2 _ my
  obtain ⟨_, i, pi, t⟩ := B.born _ u
  obtain ⟨ls, wc⟩ := c.inv.node tip n hn
  obtain ⟨_, _, _, wc', _, _, sf⟩ := wc.anc p
  rw [(c.sim.k.node _ _ wc'.node).1] at pi
  exact ⟨c.key_of q ma (c.accept_iff.1 ac).1.1, born_ne.2 ⟨i, (c.sim.k.node tip n hn).1 ▸ sf.subset pi, (c.id_iff z q).2 rfl ▸ t⟩⟩
theorem v_ask {a i d tip pol rc} (h : step EE w (.ask a i d tip pol rc) = some v) : Vo g w v s := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  cases h
  refine ⟨_, rfl, vd_of rfl (put?_ok ..) ?_⟩
  rw [c.credited B hn]; cases Option.filter _ (noteAt w i) <;> rfl
end
variable (L : Blks accts roles w s)
include L
theorem takes_iff {tip : Nat} {n p z is} {q : Req (Note Term) Term} (hn : w.nodes[tip]? = some n)
    (A : All2 (fun (x : Acct × NRef) (y : Acct × Note Term) => (x.1 = y.1 ∧ x.1.1 = p) ∧ NM w s (CoreLeakView.ref s x.2).1 y.2 ∧
      ((CoreLeakView.ref s x.2).1.key = some x.1 ∧ s.t.born tip (CoreLeakView.ref s x.2).1 ≠ []) ∧ s.t.credited tip x.1 (CoreLeakView.ref s x.2) = true) is q.ins)
    (cap : q.memo.length ≤ 32768 ∧ q.ext.coin + q.ext.till < 2 ^ 32) : Takes g s tip is (q.outs.map (·.2.1)) q.pub q.cap q.ext ↔
      (draft oo P ((DeliverySim.ar n).live oo P HH) (ksOf oo EE p) ((n.chain.length - 1) / P.E) q z).isSome = true := by
  have nd := all2_nodup (f := fun x => (CoreLeakView.ref s x.2).1) (k := (·.2.cm oo)) A fun _ _ _ _ a b =>
    (c.uq.nm _ _ _ _ a.2.1 b.2.1).trans ⟨fun e => e ▸ rfl, Key.cm_inj⟩
  have sv : sumV (q.ins.map (·.2)) = ((is.map fun x => (CoreLeakView.ref s x.2).1.v).sum : Nat) := by
    rw [sumV, List.map_map, all2_map_eq (k := (·.2.v.toNat)) A fun _ _ a => (c.val a.2.1).1]; exact Cv.cast_sum ..
  have so : sumO q.outs = ((q.outs.map (·.2.1)).sum : Nat) := Cv.cast_sum ..
  have lv : (∀ x ∈ is, CoreLeakView.spent s tip (CoreLeakView.ref s x.2).1 = false) ↔ ∀ y ∈ q.ins, (DeliverySim.ar n).live oo P HH ((ksOf oo EE p y.1).mkk oo P y.2) = true :=
    ⟨fun f y m => by
      obtain ⟨x, u, ⟨e, rfl⟩, a, b, _⟩ := all2_r A y m
      have := f x u; rw [c.spent L hn a b.1 b.2] at this; rw [← e]; exact Bool.not_eq_false' _ ▸ this,
    fun f x m => by
      obtain ⟨y, u, ⟨e, rfl⟩, a, b, _⟩ := all2_l A x m
      have := f y u; rw [← e] at this; rw [c.spent L hn a b.1 b.2, Bool.not_eq_false']; exact this⟩
  have ln := DeliverySim.all2_len A
  have fi := Cv.fold_iff q.outs (bFold P q) (·.2.1) (bTot q) q.cap P.MAX.toNat q.ins.length fun ⟨y, _, f⟩ => by
    simp only [bFold, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, List.all_eq_false] at f
    refine ⟨f.1.1.2, fun k => ?_⟩; obtain ⟨z, m, t⟩ := f.2.resolve_left (by simp [List.length_eq_zero_iff.1 k])
    exact ⟨z, m, by simp [bFold, t]⟩
  rw [bTot, sv] at fi
  have gr : (bGr oo P q).isSome = true ↔ q.ext.coin ≠ 0 ∨ 0 < q.ins.length := by
    unfold bGr bLeast; split <;> cases q.ins <;> simp [*]
  have := (c.node hn).2.2.2; have := Nat.pow_le_pow_right (n := 2) (by omega) c.d.ok.d.2
  have := Nat.div_le_self (n.chain.length - 1) P.E; have := c.dl.win
  have it : ∀ {α β} {b : Bool} {o : Option α} {f : α → β}, (if b then o.map f else none).isSome = true ↔ b = true ∧ o.isSome = true := by
    intro _ _ b o _; cases b <;> simp
  rw [draft_eq, it, gr]
  simp only [Takes, bGuard, bW, bN, bTot, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map,
    List.map_map, Function.comp_def, nd, lv, sv, so, c.dl.cap.2.2.1, c.dl.cap.2.2.2.1, ← List.length_pos_iff, ln,
    List.length_map, List.length_nil, Nat.add_zero, UInt64.size, UInt64.toNat_zero]
  exact ⟨fun ⟨_, ⟨a, b⟩, d, e, f, k, l, m, o⟩ => let ⟨x, y, z⟩ := (fi (by omega)).2 ⟨e, k, l⟩; ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, x⟩, f⟩, decide_eq_true z⟩, m⟩, y⟩, a⟩, b⟩, by omega⟩, by omega⟩, by omega⟩, cap.1⟩, o⟩,
    fun ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d, e⟩, f⟩, l⟩, m⟩, k⟩, a⟩, b⟩, _⟩, _⟩, _⟩, _⟩, o⟩ => let ⟨x, y, z⟩ := (fi d).1 ⟨e, k, of_decide_eq_true l⟩
      ⟨fun x u => let ⟨_, _, t⟩ := all2_l A x u; t.2.2.2, ⟨a, b⟩, by omega, x, f, y, z, m, o⟩⟩
variable (B : Box w s)
include B
theorem v_credit {a i d tip} (h : step EE w (.credit a i d tip) = some v) : ∃ e, v.ev = e :: w.ev ∧ Vd g s e ∧
    ∀ τ', DeliverySim.Ext w s τ v (CoreLeakView.lowerEv g s e) τ' → Box v (CoreLeakView.lowerEv g s e) := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  dsimp only at h
  generalize e : Prod.fst (Option.getD _ _) = ok at h
  have key : ((CoreLeakView.ref s i).2 && s.t.inbox.any (fun x => x.1 = a && x.2.1.id = (CoreLeakView.ref s i).1.id && (s.t.node tip).path.contains x.2.2) &&
      (CoreLeakView.ref s i).1.key = some a && s.t.born tip (CoreLeakView.ref s i).1 != [] && !CoreLeakView.spent s tip (CoreLeakView.ref s i).1) = ok ∧ (ok = true →
      ∃ m, NM w s (CoreLeakView.ref s i).1 m ∧ s.t.born tip (CoreLeakView.ref s i).1 ≠ [] ∧ (noteAt w i).filter (fun m => (inboxAt w a.1 n).contains (a, m)) = some m) := by
    subst e
    cases q : noteAt w i with
    | none => rw [c.sim.p.ref i, q]; exact ⟨rfl, nofun⟩
    | some m =>
      obtain ⟨nm, r⟩ := c.nm_of q
      have bx : (s.t.inbox.any fun x => x.1 = a && x.2.1.id = (CoreLeakView.ref s i).1.id && (s.t.node tip).path.contains x.2.2) =
          (inboxAt w a.1 n).contains (a, m) := by
        rw [Bool.eq_iff_iff, List.contains_iff_mem, mem_inboxAt, (c.sim.k.node tip n hn).1]
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, true_and]
        exact ⟨fun ⟨y, my, ⟨p, t⟩, u⟩ => let ⟨_, z, o⟩ := B.bx.1 y my; ⟨_, u, p ▸ (c.id_iff z nm).1 t ▸ o⟩,
          fun ⟨j, u, o⟩ => let ⟨_, z, my⟩ := B.bx.2 _ o; ⟨_, my, ⟨rfl, (c.id_iff z nm).2 rfl⟩, u⟩⟩
      rw [r, bx, Option.filter_some]
      cases b : (inboxAt w a.1 n).contains (a, m) with
      | false => exact ⟨rfl, nofun⟩
      | true =>
        obtain ⟨_, j, pj, o⟩ := mem_inboxAt.1 (List.contains_iff_mem.1 b)
        have bn : s.t.born tip (CoreLeakView.ref s i).1 ≠ [] := let ⟨_, z, my⟩ := B.bx.2 _ o
          born_ne.2 ⟨j, (c.sim.k.node tip n hn).1 ▸ pj, (c.id_iff z nm).2 rfl ▸ (B.tag _ my).2⟩
        refine ⟨Bool.eq_iff_iff.2 (Iff.trans ?_ c.accept_iff.symm), fun _ => ⟨m, nm, bn, rfl⟩⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, true_and]
        exact ⟨fun ⟨⟨k, l⟩, u⟩ => ⟨⟨(c.key_pk nm k).2, (c.born L hn nm bn).1⟩, by simpa [c.spent L hn nm k bn] using u⟩, fun ⟨⟨k, l⟩, u⟩ =>
          have k := c.key_of nm (c.inv.inbox _ o) k; ⟨⟨k, bn⟩, by simpa [c.spent L hn nm k bn] using u⟩⟩
  have hs : ∃ z, CoreLeakView.lowerEv g s (.credit a i tip ok) =
      CoreLeakView.put (if ok then { s with t.credits := (a, (CoreLeakView.ref s i).1.id, tip) :: s.t.credits } else s) z .nil ok := by
    rw [← key.1]; exact ⟨_, rfl⟩
  obtain ⟨z, hs⟩ := hs
  cases ok <;> cases h <;> refine ⟨_, rfl, vd_of rfl (by rw [hs]; rfl) .rfl, ?_⟩ <;> rw [hs] <;> intro _ x
  · exact B.frame x ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  · obtain ⟨m, nm, bn, q⟩ := key.2 rfl
    refine ⟨?_, B.bx, B.tag, List.forall_mem_cons.2 ⟨⟨c.sim.k.len.2.2 ▸ (List.getElem?_eq_some_iff.1 hn).1, born_ne.1 bn⟩, B.born⟩⟩
    rw [q]
    exact ⟨List.forall_mem_cons.2 ⟨⟨_, m, nm, rfl, .head _⟩, fun y my => let ⟨_, _, p, t, u⟩ := B.cr.1 y my; ⟨_, _, p, t, .tail _ u⟩⟩,
      List.forall_mem_cons.2 ⟨⟨_, nm, .head _⟩, fun y my => let ⟨_, p, u⟩ := B.cr.2 y my; ⟨_, p, .tail _ u⟩⟩⟩
theorem v_plan {p d tip q tape} (h : step EE w (.plan p d tip q tape) = some v) (cap : q.len ≤ 32768 ∧ q.ext.coin + q.ext.till < 2 ^ 32) :
    Vo g w v s := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, u, h⟩ := h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, -, h⟩ := h
  have own : ∀ x ∈ q.ins, x.1.1 = p := by simpa using (Bool.and_eq_true_iff.1 (LedgerRules.guard_some.1 u)).2
  have ov : outs.map (·.2.1) = q.outs.map (·.2.1) := by
    rw [← zipIdx_fst (·.2.1) q.outs 0]
    exact (all2_map_eq (all2_mapM ho) fun _ _ e => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl).symm
  have ol : outs.length = q.outs.length := by simpa using congrArg List.length ov
  dsimp only at h
  generalize List.eraseDups (w.hkeys ++ _) = hk at h
  generalize e : List.map _ (outs.zip q.outs) = os at h
  have ev : os.map (·.2.1) = outs.map (·.2.1) := by
    rw [← e, ov, List.map_map, ← List.map_snd_zip (l₁ := outs) (Nat.le_of_eq ol.symm), List.map_map, List.map_snd_zip (Nat.le_of_eq ol.symm)]; rfl
  have vd : ∀ {r k ks b}, (Takes g s tip q.ins (outs.map (·.2.1)) q.pub q.cap q.ext ↔ b = true) →
      Vd g s (.plan r p tip q.ins os q.pub q.cap k q.memo q.len q.ext ks tape b) :=
    fun a => let ⟨_, x, y⟩ := Cv.plan_no (g := g) (s := s) ..; vd_of rfl x (beq_iff_eq.trans (y.trans (ev ▸ a)))
  split at h
  · cases h
    rename_i hi
    refine ⟨_, rfl, (vd ⟨fun a => ?_, nofun⟩)⟩
    have := mapM_isSome (g := fun x : Acct × NRef => ((noteAt w x.2).filter (LedgerRules.credited w n x.1)).map fun m => (x.1, m))
      fun x m => Option.isSome_map.trans ((c.credited B hn).symm.trans (a.1 x m))
    exact nomatch (congrArg Option.isSome hi).symm.trans this
  rename_i ins hi
  have key := c.takes_iff L (p := p) (z := Env.coin EE (if tape = 0 then w.t else tape - 1) 0)
    (q := ⟨ins, outs, q.pub, q.cap, chg, (List.range q.len).map (Env.memo EE (2 * q.memo)), q.ext⟩) hn
    (all2_imp (all2_mem (all2_mapM hi)) fun x y ⟨mx, e⟩ => by
      obtain ⟨m, a, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨b, k⟩ := Option.filter_eq_some_iff.1 a
      exact ⟨⟨rfl, own x mx⟩, (c.nm_of b).1, c.cred B hn (c.nm_of b).1 k, (c.credited B hn).trans (congrArg Option.isSome a)⟩)
    (by simpa using cap)
  split at h <;> rename_i hp
  · cases h
    refine ⟨_, rfl, (vd ⟨fun a => ?_, nofun⟩)⟩
    obtain ⟨_, e, _⟩ := part_some (low := fun _ => 0) (dk := ()) (co := fun i => Env.coin EE _ (2 * i)) c.d.ok (key.1 a)
    exact nomatch hp.symm.trans e
  · generalize hw : List.foldl _ _ _ = w1 at h
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { ({ w with hkeys := hk } : World _) with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
    cases h
    obtain ⟨_, a, _⟩ := part_inv (E := EE) hp
    exact ⟨_, rfl, (vd ⟨fun _ => rfl, fun _ => key.2 (Option.isSome_iff_exists.2 ⟨_, a⟩)⟩)⟩
omit c L B in
theorem made_tag {f : Form} {n} (m : n ∈ AllowedLeakage.made f) : .cm n.id ∈ tags f := by
  rw [tags_eq]; rcases List.mem_append.1 m with m | m
  · obtain ⟨a, u, rfl⟩ := List.mem_map.1 m; obtain ⟨u, q⟩ := List.mem_filter.1 u
    exact .tail _ (List.mem_flatMap.2 ⟨a, u, by simp [nm0, show a.spend = false by simpa using q]⟩)
  · split at m
    · cases List.mem_singleton.1 m; exact .head _
    · cases m
omit L in
theorem box_block {tip b tab held vs hon} (h : addBlock EE w tip b tab held vs hon = v)
    (hb : hon = true → ∃ ks, vs.mapM w.pack? = some ks ∧ List.Perm b (ks.map (·.pack))) {e} (ev : v.ev = e :: w.ev) (ac : PostAnswers.actE s e = true)
    (x : DeliverySim.Ext w s τ v (CoreLeakView.lowerEv g s e) τ') : Box v (CoreLeakView.lowerEv g s e) := by
  have cr : v.credits = w.credits := by
    subst h; unfold addBlock; split; · rfl
    extract_lets id xs mail w1
    obtain ⟨ns, e⟩ : ∃ ns, w1 = { w with names := ns } := chg_names w _
    clear_value w1; subst e; rfl
  rcases PostAnswers.block_ok c.inv h with ⟨_, rfl⟩ | ⟨_, _, ep, fm, _, _, _, _, _, _, q, bg, _, _, _, _, _, a5, _⟩
  · cases ev; exact B.frame x ⟨rfl, rfl⟩ (low_box rfl)
  cases ev.symm.trans q
  obtain ⟨_, _, _, lo⟩ := low_node (g := g) (s := s) w.nodes.length tip ep vs fm hon
  have lb : let u := CoreLeakView.lowerEv g s (.block w.nodes.length tip ep vs fm hon true); u.t.credits = s.t.credits ∧ u.t.inbox = s.t.inbox ++
      (((fsOf s w.nodes.length vs fm hon).filter (·.p.me % 2 = 0)).flatMap AllowedLeakage.made).filterMap fun n => n.key.map (·, n, w.nodes.length) := by
    cases hon
    · exact ⟨rfl, rfl⟩
    · exact ⟨(put_box ..).2.1, (put_box ..).2.2⟩
  refine B.grow x ⟨cr, a5⟩ ⟨lo ▸ List.prefix_append .., lb⟩ (BG.fmap (R := NM w s) ?_ fun a b r => ?_) fun y m => ?_
  · unfold fsOf; split <;> rename_i pu
    · obtain ⟨h1, pu⟩ := Bool.and_eq_true_iff.1 pu; obtain ⟨ks, mk, bp⟩ := hb h1
      have A := PostAnswers.all2_and (Q := fun u => (s.t.pack u).1.own = []) (all2_mapM mk) (by simpa using pu)
      have pm : BG (FM w s) (vs.flatMap (CoreLeakView.ents s)) (ks.map (·.pack)).flatten := BG.flat ⟨_, A, .refl _⟩ fun _ _ e => (c.sim.k.yes _ _ e.1 e.2).2.1.2.2.2.2
      replace pm := pm.perm bp.symm.flatten
      have fs : (vs.map fun u => (s.t.pack u).1).flatMap (·.forms) = (vs.flatMap (CoreLeakView.ents s)).map (·.1) := by
        rw [List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
        exact congrArg _ (List.map_congr_left fun u m => let ⟨_, _, e⟩ := all2_l A u m; (c.sim.k.yes _ _ e.1 e.2).2.1.1)
      rw [fs, List.filter_eq_self.2 fun f m => ?_, List.flatMap_map]
      · exact pm.flat fun _ _ => fm_made c.sim.p c.uq
      · obtain ⟨y, u, rfl⟩ := List.mem_map.1 m; obtain ⟨_, _, r, x, _, k, _, f, _⟩ := pm.l y u
        rw [f]; simp [CoreLeakView.formOf, (c.sim.p.yes r x k.1).hd.2.1]
    · obtain ⟨_, h2, h3⟩ := PostAnswers.held_ok c.sim.p c.uq (PostAnswers.act_forms ac) bg
      rw [h3 _ fun f i => by cases e : f.plan <;> simp only [formI, hostF, e]; omega]; exact h2
  · rw [(c.uq.key a b r).1]; cases a.key; exact .nil; exact .cons ⟨⟨rfl, rfl⟩, r⟩ .nil
  · obtain ⟨n, u, t⟩ := List.mem_filterMap.1 m; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 t
    obtain ⟨f, mf, u⟩ := List.mem_flatMap.1 u
    refine ⟨by simp [lo, c.sim.k.len.2.2], f, ?_, made_tag u⟩
    rw [Tab.node, lo, ← c.sim.k.len.2.2, List.getElem?_concat_length]; exact c.sim.k.len.2.2 ▸ (List.mem_filter.1 mf).1
/-- Box is kept by every move of the class -/
theorem box_step {m e} (h : step EE w m = some v) (ev : v.ev = e :: w.ev) (ac : PostAnswers.actE s e = true)
    (x : DeliverySim.Ext w s τ v (CoreLeakView.lowerEv g s e) τ') : Box v (CoreLeakView.lowerEv g s e) := by
  rcases step_box h with ⟨_, _, _, _, _, _, q, hb⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, q, ⟨_, _, _, rfl⟩ | ⟨k, a⟩⟩
  · exact c.box_block B q hb ev ac x
  · obtain ⟨_, q, _, k⟩ := c.v_credit L B h; cases ev.symm.trans q; exact k _ x
  · cases ev.symm.trans q; cases ac
  · cases ev.symm.trans q; exact B.frame x a (low_box k)
end Cw
end LedgerRules.Criterion.CoalitionObjects
