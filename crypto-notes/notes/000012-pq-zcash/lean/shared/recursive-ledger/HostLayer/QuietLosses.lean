import HostLayer.SigningDeviceDisk
import LedgerRules.SignThenProveLosses
import LedgerRules.AggTraces
/-! The losses are played without a stolen disk and without a hostile press, so a disk and a stricter device keep them. -/
set_option linter.unusedSectionVars false
namespace LedgerRules
open List
def noisy {W} {c : Core W} (m : Move c) : Bool := HostCore.theft m || StrictDevice.hostile m
def QuietG (D : Design) (mde : Mode) (g : Game) : Prop := ∀ lt accts roles (ms : List (Move (D Term (symOps lt)))) w, StrictTotal lt → ms.any noisy = false →
    run (symEnv accts roles lt) (World.start _) ms = some w → win mde (symEnv accts roles lt) w g = false
theorem kept {D : Design} {X : HostCore.Fam D} {priv} (L : X.Law priv) {Y : StrictDevice.Fam X.design} (S : Y.Law) {mde g} (hg : g ∉ [Game.stateless, .reprove, .bump, .refork])
    (h : ¬ QuietG D mde g) : ¬ Meets X.design mde g ∧ ¬ Meets Y.design mde g := by
  suffices ¬ Meets Y.design mde g from ⟨fun m => this (StrictDevice.meets S m), this⟩
  refine fun m => h fun lt a r ms v t q e => Bool.eq_false_iff.2 fun z => ?_
  obtain ⟨_, L⟩ := L Term (symOps lt)
  have n := fun x u => Bool.or_eq_false_iff.1 (Bool.eq_false_iff.2 (any_eq_false.1 q x u))
  obtain ⟨w, e, z⟩ := HostCore.win_up L hg (fun _ x u => (n x u).1) e z
  exact StrictDevice.lost S t (any_eq_false.2 (forall_mem_map.2 fun x u => by have := (n x u).2; cases x <;> first | exact Bool.false_ne_true | cases this)) e z m
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {mde : Mode} {w v : World c}
theorem q_app {a b : List (Move c)} (x : a.any noisy = false) (y : b.any noisy = false := by rfl) : (a ++ b).any noisy = false := by rw [any_append, x, y]; rfl
theorem held_startQ {cn} (wt : c.wait = 0) (acc : ∀ k d ch b b' y, (c.accept k d ch b y).1 = (c.accept k d ch b' y).1)
    (one : ∀ ks dk ch pl ss f dp co z, c.prove ks dk ch pl ss [] f dp co = some z → ∃ t, c.txs (c.mkBlk ch [z.1]) = [t] ∧ (c.head t).ext.coin = cn pl)
    (met : ∀ g ∈ [Game.reprove, .authority, .receive], ∀ ms w, run E (World.start c) ms = some w → win .any E w g = false)
    {ms} (qt : any ms noisy = false) (t : (run E (World.start c) ms).any (fun w => primed E mde cn w && (noteAt w (.out 0 0)).all (c.value · ≤ 9)) = true) :
    ∃ ms z b a m, any ms noisy = false ∧ run E (World.start c) ms = some z ∧ fair mde z = true ∧ z.nodes[1]? = some b ∧ (a, m, 1) ∈ held z b ∧ noteAt z (.out 0 0) = some m ∧
      c.value m ≤ 9 ∧ z.planL.all (·.1.seeds.isEmpty) = true ∧ ∀ n ∈ z.nodes, n.chain.length ≤ 1 := by
  obtain ⟨w, r, t⟩ := (Option.any_eq_true _ _).1 t
  obtain ⟨t, v9⟩ := Bool.and_eq_true_iff.1 t
  simp only [primed, Bool.and_eq_true, Option.any_eq_true, Bool.not_eq_true', List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨f, fz⟩, n1⟩, sd⟩, bd⟩, x, hx, ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, m, hm, ⟨vm, am⟩, pm⟩ := t
  have hn : w.nodes[0]? = some _ := pre_get (run_ok inv_start r).1.le.nodes rfl
  have nw : w.nodes = [⟨[0], [], c.init, [], true⟩] := by
    obtain ⟨y, e⟩ := length_eq_one_iff.1 n1; rw [e] at hn ⊢; cases hn; rfl
  have no : ∀ {ms w g t n}, g ∈ [Game.reprove, .authority, .receive] → run E (World.start c) ms = some w → fair .any w = true → w.nodes[t]? = some n →
      winAt E w t n g = false := fun {ms w g t n} hg r f hn => Bool.eq_false_iff.2 fun a => Bool.eq_false_iff.1 (met g hg ms w r) (Bool.and_eq_true_iff.2
    ⟨by rw [f, (fair_fair0 f).1]; simp, any_eq_true.2 ⟨(_, t), mem_zipIdx_iff_getElem?.2 hn, a⟩⟩)
  have a := any_eq_false.1 (no (g := .reprove) (by decide) r fz hn) (x, 0) (mem_planL.2 hx)
  simp only [t1, t2, t3, t4, t5, t6, hn, zipIdx_cons, zipIdx_nil, any_cons, any_nil, all_nil,
      Option.any_some, beq_self_eq_true, Bool.not_false, Bool.or_true, Bool.true_or, Bool.and_self, Bool.true_and, Bool.or_false, Bool.not_eq_true] at a
  have a := any_eq_false.1 a 0 (by simp [diskIds])
  simp only [Bool.not_eq_true', Bool.not_eq_false, Option.any_eq_true, any_eq_true, Bool.and_eq_true, beq_iff_eq] at a
  obtain ⟨b, e, y, my, ty, -⟩ := a
  obtain ⟨x', k, _, tb, st, a, _, ⟨_, _, _, pr, _⟩, _, eb⟩ := (prove_mine hn rfl hn).1 e
  cases hx.symm.trans a
  obtain ⟨tx, q1, q2⟩ := one _ _ _ _ _ _ _ _ _ pr
  obtain ⟨mv, xe⟩ : ∃ mv, b.exec = [⟨c.head tx, mv, 1, 0, (planOf w (c.head tx).txid).isSome⟩] :=
    ⟨_, by rw [eb]; simp only [child, linkOn, Link.exec, q1, n1, nextEpoch, length_nil, Nat.zero_div, map_cons, map_nil, nil_append]; rfl⟩
  have pa : b.path = [1, 0] := by rw [eb, ← n1]; rfl
  have cl : b.chain.length = 1 := by rw [eb]; rfl
  have my' := (mem_filter.1 my).1
  rw [xe] at my'; cases mem_singleton.1 my'
  have pl : (planOf w (c.head tx).txid).isSome = true := by rw [← ty] at t8; exact t8
  obtain ⟨v, o, s, e1, _, e3, e4, e5, _⟩ := step_prove (E := E) (r := 0) (d := 0) (f := x.req.cap) (dp := 0) hn rfl hn
  rw [s, Option.bind_some] at e
  obtain ⟨_, _, _, _, v1⟩ := prove_ev' s
  obtain ⟨n', ks, tb, st, a', mx, hk, ft, eu⟩ := tryMine_iff.1 e
  obtain ⟨_, _, xx⟩ := extend_iff.2 ⟨n', tb, st, a', ft, eu⟩
  have s2 := step_mine (E := E) a' mx hk
  obtain ⟨S, nd, -⟩ := addBlock_eq (E := E) (tip := 0) (b := c.mkBlk n'.chain (ks.map (·.pack))) (tab := ks.flatMap (·.tab))
    (held := (ks.flatMap fun k => (c.claims k.pack).2).filter v.log.contains) hk
  obtain ⟨_, _, _, _, _, ev⟩ := addBlock_ev (E := E) (w := v) (tip := 0) (b := c.mkBlk n'.chain (ks.map (·.pack))) (tab := ks.flatMap (·.tab))
    (hd := (ks.flatMap fun k => (c.claims k.pack).2).filter v.log.contains) (vs := [w.packs.length])
  rw [xx, e1, nw] at nd
  generalize addBlock E v 0 _ _ _ _ true = u at S nd ev s2
  have hb : u.nodes[1]? = some b := by rw [nd]; rfl
  have sh : ∀ n ∈ u.nodes, n.chain.length ≤ 1 := by rw [nd]; simp [cl]
  have r2 : run E (World.start c) (ms ++ [.prove 0 0 0 x.req.cap 0 [], .mine 0 [w.packs.length]]) = some u := by
    unfold run at r ⊢; simp [foldlM_append, r, s, s2]
  have fu : ∀ mde, fair mde w = true → fair mde u = true := fun _ => fair_keep (l := [_, _]) (by rw [ev, v1]; rfl) rfl (S.plans.trans e5) sd sh
  have ap := any_eq_false.1 (no (g := .authority) (by decide) r2 (fu _ fz) hb) _ my
  simp only [approved, Bool.not_eq_true', Bool.not_eq_false, any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ap
  obtain ⟨Ds, sb, ⟨⟨⟨⟨_, h⟩, _⟩, _⟩, _⟩, _⟩ := ap
  obtain ⟨y, yd, _⟩ := h.resolve_left (by omega)
  obtain ⟨yp, ag⟩ := mem_filter.1 ((mem_subs.1 sb).subset yd)
  have mo := contains_iff_mem.1 (all_eq_true.1 pm y (by rwa [S.presses, e3] at yp))
  have so : sv m ∈ mv.outs := by
    obtain ⟨_, _, z⟩ := (Option.any_eq_true ..).1 (Bool.and_eq_true_iff.1 ag).2
    obtain ⟨_, z, _⟩ := (Option.any_eq_true ..).1 z
    exact (take?_subperm z).subset (mem_map_of_mem (mem_append_left _ mo))
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 am
  have bu : u.bad = [] := S.bad.trans (e4.trans bd)
  have af : after b 1 = [] := by simp [after, xe]
  have rc := any_eq_false.1 (Bool.eq_false_iff.2 (any_eq_false.1 (no (g := .receive) (by decide) r2 (fu _ fz) hb) _ (mem_filter.1 my).1)) y yp
  simp only [bu, ag, contains_nil, Bool.not_false, Bool.true_and, Bool.not_eq_true] at rc
  have rc := any_eq_false.1 rc m (mem_append_left _ mo)
  simp [so, af, vm, wt, honestAcct, ha, bu, pl] at rc
  have nt : noteAt u (.out 0 0) = some m := by rw [← hm]; simp only [noteAt, World.plan?, S.plans, e5]
  obtain ⟨z, s3, z1, z2, z3, z4, z5⟩ : ∃ z, step E u (.credit a (.out 0 0) 0 1) = some z ∧ z.nodes = u.nodes ∧ z.plans = u.plans ∧ z.bad = u.bad ∧
      z.credits = (a, m, 1) :: u.credits ∧ z.ev = .credit a (.out 0 0) 1 true :: u.ev := by
    have ok := (acc _ _ _ (inboxAt u a.1 b) _ _).trans rc.2
    rw [step]
    simp [hb, nt, rc.1, diskOf, ok, Option.filter, World.emit, World.save]
    exact nofun
  have pz := z2.trans (S.plans.trans e5)
  refine ⟨ms ++ [.prove 0 0 0 x.req.cap 0 [], .mine 0 [w.packs.length]] ++ [.credit a (.out 0 0) 0 1], z, b, a, m, q_app (q_app qt), by
    unfold run at r2 ⊢; rw [foldlM_append, r2]; simp [s3], fair_keep (l := [_, _, _]) (by rw [z5, ev, v1]; rfl) rfl pz sd (z1 ▸ sh) f, z1 ▸ hb,
    by simp [pa, held, z3, z4, bu, vm, af], by rw [← nt]; simp only [noteAt, World.plan?, z2], by simpa [hm] using v9, by rw [← sd, World.planL, pz]; rfl, z1 ▸ sh⟩
theorem order_lostQ {cn} (wt : c.wait = 0) (acc : ∀ k d ch b b' y, (c.accept k d ch b y).1 = (c.accept k d ch b' y).1)
    (one : ∀ ks dk ch pl ss f dp co z, c.prove ks dk ch pl ss [] f dp co = some z → ∃ t, c.txs (c.mkBlk ch [z.1]) = [t] ∧ (c.head t).ext.coin = cn pl)
    (met : ∀ g ∈ [Game.reprove, .authority, .receive], ∀ ms w, run E (World.start c) ms = some w → win .any E w g = false)
    (sw : ∀ ms (w : World c) t n y, run E (World.start c) ms = some w → fair mde w = true → w.nodes[t]? = some n → y ∈ held w n → sweep E w y.1 y.2.1 t 0 = true)
    (need : ∀ (w : World c) G r x ch co z, Inv E w G → w.plan? r = some x → x.req.ins ≠ [] → x.p ∉ w.bad → (∃ a ∈ E.accts, a.1 = x.p) →
      c.prove (keys c E x.p) c.disk0 ch x.plan x.sigs [] 0 0 co = some z → runSteps E w none [] [] (z.2.1.filter (unbare E (c.sreq x.plan x.p))) = none)
    {ms} (qt : any ms noisy = false) (t : (run E (World.start c) ms).any (fun w => primed E mde cn w && (noteAt w (.out 0 0)).all (c.value · ≤ 9)) = true) :
    ∃ ms w, any ms noisy = false ∧ run E (World.start c) ms = some w ∧ win mde E w .order = true := by
  obtain ⟨ms, w, n, a, m, qt, r, f, hn, hy, nt, v9, sd, sh⟩ := held_startQ wt acc one met qt t
  have i := run_inv r
  have cr := mem_filter.1 hy
  have ha : a ∈ E.accts := (i.credit _ cr.1).1
  simp only [Bool.and_eq_true, Bool.not_eq_true', contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at cr
  have hc : credited w n a m = true := any_eq_true.2 ⟨_, cr.1, by simp [cr.2.1.2]⟩
  obtain ⟨-, pl, pt, d1, pl', D, ss, k, cl, tb, st, u1, u2, u3, ⟨s0, dk, t0, u4, u5, -⟩, -⟩ := (sweep_iff i hn ha hc (Nat.zero_le _)).1 (sw _ _ _ _ _ r f hn hy)
  have nu : ∀ e ∈ w.ev, e.uses ≠ some w.plans.length := fun x hx a => Nat.lt_irrefl _ (i.joins x hx _ a)
  obtain ⟨v1, e, s1, k1, l1, p1, ev, je, oe, -, q1⟩ := step_plan1 (d := 0) hn ha nt hc (Nat.zero_le _)
  have nu1 : ∀ e ∈ v1.ev, e.uses ≠ some w.plans.length := ev ▸ forall_mem_cons.2 ⟨by simp [je], nu⟩
  have ac : acts v1 [w.plans.length] = 1 := by
    have := acts_emit (w := w) e .nil w.plans.length
    rw [i.noActs _ (Nat.le_refl _), oe] at this
    unfold acts at this ⊢; rw [ev]; exact this.trans (by simp [Option.filter_some])
  obtain ⟨v2, e2, s2, k2, l2, p2, d2, ev2, j2, n2, q2⟩ := step_join0 (E := E) (w := v1) (r := w.plans.length) (by simp [q1]) nu1
  obtain ⟨v3, s3, k3, d3, q3⟩ := step_press (E := E) (w := v2) (r := w.plans.length) («to» := []) (by simp [n2, q1])
    (ev2 ▸ forall_mem_cons.2 ⟨fun _ => j2, fun x hx a => absurd a (nu1 x hx)⟩)
  have i3 := (step_ok (step_ok (step_ok i s1).inv s2).inv s3).inv
  have nd : v3.nodes = w.nodes := by rw [k3.nodes, k2.nodes, k1.nodes]
  have b3 : v3.bad = w.bad := by rw [k3.bad, k2.bad, k1.bad]
  have t3 : v3.t = w.t + 3 := by rw [k3.t, k2.t, k1.t]
  rw [u1] at q1
  rw [show v1.plan? w.plans.length = _ by rw [World.plan?, q1, getElem?_concat_length, Option.join_some], ac, Option.map_some, Option.bind_some] at q2
  erw [u2] at q2
  obtain ⟨x, D', ss', h2, -, sg, h3, l3, -⟩ := q3.resolve_right fun g => nomatch u3.symm.trans (g.2 _ q2 rfl)
  cases q2.symm.trans h2; cases u3.symm.trans sg
  obtain ⟨us, ok, e3⟩ := press_seeds s3 (join_seeds s2 fun x mx => (mem_append.1 (q1 ▸ mx)).elim (fun q => by
    obtain ⟨j, q⟩ := getElem?_of_mem q
    exact isEmpty_iff.1 (all_eq_true.1 sd (x, j) (mem_planL.2 (by simp [World.plan?, q])))) fun q => by cases mem_singleton.1 q; rfl)
  obtain ⟨_, _, _, _, e1⟩ := plan_ev s1
  refine ⟨ms ++ [_, _, _], v3, q_app qt ?q, by unfold run at r ⊢; simp only [foldlM_append, r, foldlM_cons, foldlM_nil, Option.bind_eq_bind, Option.bind_some]; rw [s1, Option.bind_some, s2, Option.bind_some, s3]; rfl,
    Bool.and_eq_true_iff.2 ⟨?_, any_eq_true.2 ⟨(n, 1), mem_zipIdx_iff_getElem?.2 (nd ▸ hn), Bool.or_eq_true_iff.2 (.inr (any_eq_true.2
      ⟨_, mem_planL.2 h3, Bool.and_eq_true_iff.2 ⟨rfl, (Option.any_eq_true ..).2 ⟨_, t3 ▸ u4, Bool.and_eq_true_iff.2 ⟨?_, ?_⟩⟩⟩⟩))⟩⟩⟩
  case q => rfl
  · have s : ∀ n, seedsOn v3 n = [] := fun n => flatMap_eq_nil_iff.2 fun _ _ => flatMap_eq_nil_iff.2 fun y m =>
      us _ (mem_of_getElem? (Option.join_eq_some_iff.1 (mem_planL.1 (mem_filter.1 m).1)))
    show fair mde v3 = true
    cases e2 <;> try cases j2
    simp only [fair, fair0, taped, e3, ev2, e1, nd, s, all_cons, any_cons, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at f ⊢
    refine ⟨⟨⟨trivial, trivial, by simp; omega, f.1.1⟩, f.1.2.imp id fun z => ⟨⟨trivial, trivial, rfl, z.1⟩, by simp⟩⟩, f.2⟩
  · rw [runSteps_congr (w := w.signed a.1 D ss) b3 (by rw [l3, l2, l1]; rfl)]; exact Option.isSome_iff_exists.2 ⟨_, u5⟩
  · exact Option.isNone_iff_eq_none.2 (Eq.trans (congrArg (fun g => runSteps E v3 none [] [] (filter g s0)) (funext fun s => by cases s <;> rfl))
      (need v3 _ _ _ _ _ _ i3 h3 nofun (b3 ▸ cr.2.1.1.1) ⟨a, ha, rfl⟩ u4))
theorem aged_startQ {cn} (wt : c.wait = 0) (acc : ∀ k d ch b b' y, (c.accept k d ch b y).1 = (c.accept k d ch b' y).1)
    (one : ∀ ks dk ch pl ss f dp co z, c.prove ks dk ch pl ss [] f dp co = some z → ∃ t, c.txs (c.mkBlk ch [z.1]) = [t] ∧ (c.head t).ext.coin = cn pl)
    (met : ∀ g ∈ [Game.reprove, .authority, .receive], ∀ ms w, run E (World.start c) ms = some w → win .any E w g = false)
    {ms} (qt : any ms noisy = false) (t : (run E (World.start c) ms).any (primed E mde cn) = true) : ∃ ms, any ms noisy = false ∧ (run E (World.start c) ms).any (aged mde · 1) = true := by
  obtain ⟨w, r, t⟩ := (Option.any_eq_true _ _).1 t
  simp only [primed, Bool.and_eq_true, Option.any_eq_true, Bool.not_eq_true', List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨f, fz⟩, n1⟩, sd⟩, bd⟩, x, hx, ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, m, hm, ⟨vm, am⟩, pm⟩ := t
  have hn : w.nodes[0]? = some _ := pre_get (run_ok inv_start r).1.le.nodes rfl
  have nw : w.nodes = [⟨[0], [], c.init, [], true⟩] := by
    obtain ⟨y, e⟩ := length_eq_one_iff.1 n1; rw [e] at hn ⊢; cases hn; rfl
  have no : ∀ {ms w g t n}, g ∈ [Game.reprove, .authority, .receive] → run E (World.start c) ms = some w → fair .any w = true → w.nodes[t]? = some n →
      winAt E w t n g = false := fun {ms w g t n} hg r f hn => Bool.eq_false_iff.2 fun a => Bool.eq_false_iff.1 (met g hg ms w r) (Bool.and_eq_true_iff.2
    ⟨by rw [f, (fair_fair0 f).1]; simp, any_eq_true.2 ⟨(_, t), mem_zipIdx_iff_getElem?.2 hn, a⟩⟩)
  have a := any_eq_false.1 (no (g := .reprove) (by decide) r fz hn) (x, 0) (mem_planL.2 hx)
  simp only [t1, t2, t3, t4, t5, t6, hn, zipIdx_cons, zipIdx_nil, any_cons, any_nil, all_nil,
      Option.any_some, beq_self_eq_true, Bool.not_false, Bool.or_true, Bool.true_or, Bool.and_self, Bool.true_and, Bool.or_false, Bool.not_eq_true] at a
  have a := any_eq_false.1 a 0 (by simp [diskIds])
  simp only [Bool.not_eq_true', Bool.not_eq_false, Option.any_eq_true, any_eq_true, Bool.and_eq_true, beq_iff_eq] at a
  obtain ⟨b, e, y, my, ty, -⟩ := a
  obtain ⟨x', k, _, tb, st, a, _, ⟨_, _, _, pr, _⟩, _, eb⟩ := (prove_mine hn rfl hn).1 e
  cases hx.symm.trans a
  obtain ⟨tx, q1, q2⟩ := one _ _ _ _ _ _ _ _ _ pr
  obtain ⟨mv, xe⟩ : ∃ mv, b.exec = [⟨c.head tx, mv, 1, 0, (planOf w (c.head tx).txid).isSome⟩] :=
    ⟨_, by rw [eb]; simp only [child, linkOn, Link.exec, q1, n1, nextEpoch, length_nil, Nat.zero_div, map_cons, map_nil, nil_append]; rfl⟩
  have pa : b.path = [1, 0] := by rw [eb, ← n1]; rfl
  have cl : b.chain.length = 1 := by rw [eb]; rfl
  have my' := (mem_filter.1 my).1
  rw [xe] at my'; cases mem_singleton.1 my'
  have pl : (planOf w (c.head tx).txid).isSome = true := by rw [← ty] at t8; exact t8
  obtain ⟨v, o, s, e1, _, e3, e4, e5, _⟩ := step_prove (E := E) (r := 0) (d := 0) (f := x.req.cap) (dp := 0) hn rfl hn
  rw [s, Option.bind_some] at e
  obtain ⟨_, _, _, _, v1⟩ := prove_ev' s
  obtain ⟨n', ks, tb, st, a', mx, hk, ft, eu⟩ := tryMine_iff.1 e
  obtain ⟨_, _, xx⟩ := extend_iff.2 ⟨n', tb, st, a', ft, eu⟩
  have s2 := step_mine (E := E) a' mx hk
  obtain ⟨S, nd, -⟩ := addBlock_eq (E := E) (tip := 0) (b := c.mkBlk n'.chain (ks.map (·.pack))) (tab := ks.flatMap (·.tab))
    (held := (ks.flatMap fun k => (c.claims k.pack).2).filter v.log.contains) hk
  obtain ⟨_, _, _, _, _, ev⟩ := addBlock_ev (E := E) (w := v) (tip := 0) (b := c.mkBlk n'.chain (ks.map (·.pack))) (tab := ks.flatMap (·.tab))
    (hd := (ks.flatMap fun k => (c.claims k.pack).2).filter v.log.contains) (vs := [w.packs.length])
  rw [xx, e1, nw] at nd
  generalize addBlock E v 0 _ _ _ _ true = u at S nd ev s2
  have hb : u.nodes[1]? = some b := by rw [nd]; rfl
  have sh : ∀ n ∈ u.nodes, n.chain.length ≤ 1 := by rw [nd]; simp [cl]
  have r2 : run E (World.start c) (ms ++ [.prove 0 0 0 x.req.cap 0 [], .mine 0 [w.packs.length]]) = some u := by
    unfold run at r ⊢; simp [foldlM_append, r, s, s2]
  have fu : ∀ mde, fair mde w = true → fair mde u = true := fun _ => fair_keep (l := [_, _]) (by rw [ev, v1]; rfl) rfl (S.plans.trans e5) sd sh
  have ap := any_eq_false.1 (no (g := .authority) (by decide) r2 (fu _ fz) hb) _ my
  simp only [approved, Bool.not_eq_true', Bool.not_eq_false, any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ap
  obtain ⟨Ds, sb, ⟨⟨⟨⟨_, h⟩, _⟩, _⟩, _⟩, _⟩ := ap
  obtain ⟨y, yd, _⟩ := h.resolve_left (by omega)
  obtain ⟨yp, ag⟩ := mem_filter.1 ((mem_subs.1 sb).subset yd)
  have mo := contains_iff_mem.1 (all_eq_true.1 pm y (by rwa [S.presses, e3] at yp))
  have so : sv m ∈ mv.outs := by
    obtain ⟨_, _, z⟩ := (Option.any_eq_true ..).1 (Bool.and_eq_true_iff.1 ag).2
    obtain ⟨_, z, _⟩ := (Option.any_eq_true ..).1 z
    exact (take?_subperm z).subset (mem_map_of_mem (mem_append_left _ mo))
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 am
  have bu : u.bad = [] := S.bad.trans (e4.trans bd)
  have af : after b 1 = [] := by simp [after, xe]
  have rc := any_eq_false.1 (Bool.eq_false_iff.2 (any_eq_false.1 (no (g := .receive) (by decide) r2 (fu _ fz) hb) _ (mem_filter.1 my).1)) y yp
  simp only [bu, ag, contains_nil, Bool.not_false, Bool.true_and, Bool.not_eq_true] at rc
  have rc := any_eq_false.1 rc m (mem_append_left _ mo)
  simp [so, af, vm, wt, honestAcct, ha, bu, pl] at rc
  have nt : noteAt u (.out 0 0) = some m := by rw [← hm]; simp only [noteAt, World.plan?, S.plans, e5]
  obtain ⟨z, s3, z1, z2, z3, z4, z5⟩ : ∃ z, step E u (.credit a (.out 0 0) 0 1) = some z ∧ z.nodes = u.nodes ∧ z.plans = u.plans ∧ z.bad = u.bad ∧
      z.credits = (a, m, 1) :: u.credits ∧ z.ev = .credit a (.out 0 0) 1 true :: u.ev := by
    have ok := (acc _ _ _ (inboxAt u a.1 b) _ _).trans rc.2
    rw [step]
    simp [hb, nt, rc.1, diskOf, ok, Option.filter, World.emit, World.save]
    exact nofun
  refine ⟨ms ++ [.prove 0 0 0 x.req.cap 0 [], .mine 0 [w.packs.length]] ++ [.credit a (.out 0 0) 0 1], q_app (q_app qt), (Option.any_eq_true ..).2 ⟨z, by
    unfold run at r2 ⊢; rw [foldlM_append, r2]; simp [s3], Bool.and_eq_true_iff.2 ⟨fair_keep (l := [_, _, _]) (by rw [z5, ev, v1]; rfl) rfl
      (z2.trans (S.plans.trans e5)) sd (z1 ▸ sh) f, any_eq_true.2 ⟨(b, 1), mem_zipIdx_iff_getElem?.2 (z1 ▸ hb), ?_⟩⟩⟩⟩
  simp [cl, pa, xe, held, z3, z4, bu, vm, af]
theorem list_runQ (nil : ∀ ch, c.txs (c.mkBlk ch []) = []) (pos : 0 < c.E) {k} (lt : k + c.lag + c.E < 2 ^ 24)
    (sv : ∀ ms w, run E (World.start c) ms = some w → win mde E w .survive = false)
    (sw : ∀ ms w t n y, run E (World.start c) ms = some w → fair mde w = true → w.nodes[t]? = some n → y ∈ held w n → sweep E w y.1 y.2.1 t 0 = true)
    {ms} (qt : any ms noisy = false) (h : (run E (World.start c) ms).any (aged mde · k) = true) : ∃ ms w, any ms noisy = false ∧ run E (World.start c) ms = some w ∧ fair mde w = true ∧
      (win mde E w .syncList = true ∨ ∃ a m hi t, 0 < hi ∧ (session E w a m 0 0 hi true t 0).isSome = true) := by
  have go : ∀ j, k + j < 2 ^ 24 → ∃ ms w, any ms noisy = false ∧ run E (World.start c) ms = some w ∧ aged mde w (k + j) = true := fun j => by
    induction j with
    | zero => exact fun _ => let ⟨w, h⟩ := (Option.any_eq_true ..).1 h; ⟨ms, w, qt, h⟩
    | succ j ih =>
      intro l
      obtain ⟨ms, w, qt, r, a⟩ := ih (by omega)
      obtain ⟨t, v, s, a⟩ := aged_step nil (sv ms w r) l a
      exact ⟨ms ++ [.mine t []], v, q_app qt, by unfold run at r ⊢; simp [foldlM_append, r, s], a⟩
  obtain ⟨ms, w, qt, r, h⟩ := go (c.lag + c.E) (by omega)
  simp only [aged, Bool.and_eq_true, any_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨fr, ⟨n, t⟩, m, ⟨⟨a, p⟩, e⟩, y, hy, yt⟩ := h
  have hn := mem_zipIdx_iff_getElem?.1 m
  refine ⟨ms, w, qt, r, fr, Decidable.or_iff_not_imp_left.2 fun nw => Classical.byContradiction fun ns =>
    nw (Bool.and_eq_true_iff.2 ⟨fr, any_eq_true.2 ⟨_, m, any_eq_true.2 ⟨y, hy, ?_⟩⟩⟩)⟩
  have ep : 0 < tagEpoch c n := Nat.div_pos (by dsimp only at a; omega) pos
  have : synced E w [0] y.1 y.2.1 y.2.2 t n = false := by
    simp only [synced, any_cons, any_nil, Bool.or_false]
    refine any_eq_false.2 fun x mx => ?_
    have z : x.epoch = 0 := beq_iff_eq.1 (all_eq_true.1 e x (mem_filter.1 mx).1)
    rw [z, if_neg (by omega)]
    intro h
    have := all_eq_true.1 h t (mem_filter.2 ⟨contains_iff_mem.1 p, decide_eq_true yt⟩)
    simp only [hn, Option.all_some, Option.not_isSome_iff_eq_none.1 fun q => ns ⟨_, _, _, _, ep, q⟩] at this
    simp at this; omega
  rw [sw ms w t n y r fr hn hy, this]; simp
end LedgerRules
namespace LedgerRules.ChainCircuits.Boxed
open Safe List SortingForm
variable {P : Par} {Hs : Hist} {mde : Mode}
theorem run_Q [Flo P Hs] {Y : X.Kind P Hs} {lt} (t : StrictTotal lt) (L : Variants.Lv (Y Term (symOps lt)))
    (hP : P.Ok) (pv : P.Live) (law : Law (symOps lt) P Hs) (du : ∀ ok, Decl law ok) (lg : P.lag + P.E + 2 < 2 ^ 24) (h : ready Y lt mde = true) :
    QuietG Y.design mde .syncList → Listed Y.design mde lt := fun k => by
  have ev : EnvOk _ (env lt) := envOk_sym t
  let N : Slot _ P Hs := .plain law.toSound (by rw [pv.vt]; rfl)
  have lv := fun mde g (hg : g ∈ lively) ms w (r : run (env lt) (World.start _) ms = some w) => Variants.live_X (mde := mde) (N := N) L law (du _) pv.n pv.win ev
    ⟨nc_sym lt _, ev.num, hP⟩ r hg (fun _ => Variants.tmp_sym _ hP (run_inv r)) (Subset.refl _)
  obtain ⟨_, qt, h⟩ := aged_startQ rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ ch _ _ _ _ _ z e => by
      obtain ⟨_, e, _⟩ := L.inv e
      obtain ⟨_, _, _, _, q, _⟩ := prove_mem e
      have u := congrArg (fun b : Blk Term => b.flatten.map Prod.fst) ((L.mk1 ch ch z.1).1.trans (congrArg ([·]) q))
      exact ⟨_, u, rfl⟩)
    (forall_mem_cons.2 ⟨lv _ _ (by decide), forall_mem_cons.2 ⟨fun _ _ r => X.no_win (N := N) L.like ⟨nc_sym lt _, ev.num, hP⟩ (Subset.refl _) (run_inv r) ev _ _ (by decide),
      forall_mem_singleton.2 (lv _ _ (by decide))⟩⟩) rfl h
  obtain ⟨ms, w, qt, r, f, z⟩ := list_runQ (fun ch => congrArg (fun b : Blk Term => b.flatten.map (·.1)) (L.mk0 ch).1) P.E_pos (show 1 + (P.lag + 1) + P.E < _ by omega)
    (lv _ _ (by decide)) (fun _ _ _ _ _ r f hn hy => Variants.swept (N := N) L law (du _) ev pv.n pv.win ⟨nc_sym lt _, ev.num, hP⟩ (run_inv r) f
      (subset_append_left _ _) hn hy (subset_append_right _ _)) qt h
  exact ⟨ms, w, r, f, z.resolve_left (Bool.eq_false_iff.1 (k lt _ _ ms w t qt r))⟩
end LedgerRules.ChainCircuits.Boxed
namespace LedgerRules.ChainCircuits.Late
open Safe List SortingForm
open Boxed (ord)
variable {P : Par} {Hs : Hist} {em : Bool} {cap : Option Nat} {mde : Mode}
theorem lost_Q [Flo P Hs] {Y : X.Kind P Hs} (L : Variants.Lv (Y Term symOps)) (hP : P.Ok) (pv : P.Live) (law : Law symOps P Hs) (du : ∀ ok, Decl law ok)
    (need : ∀ E (w : World (X.coreX (Y Term symOps))) (p : Plan Term) (ks : Acct → PK Term) all f x1 rg ch ss co z q tb, PlanOk symOps P p (fun j => (ks (0, j)).nk) all f x1 rg →
      (X.coreX (Y Term symOps)).prove ks () ch p ss [] 0 0 co = some z → runSteps E w none [] [] (z.2.1.filter (unbare E q)) = some tb → honestKey E w p.au = false)
    (h : ready Y mde = true) : ¬ QuietG Y.design mde .order := fun k => by
  have ev : EnvOk _ (Boxed.env Term.lt) := envOk_sym ord
  let N : Slot _ P Hs := .plain law.toSound (by rw [pv.vt]; rfl)
  have lv := fun mde g (hg : g ∈ lively) ms w (r : run (Boxed.env Term.lt) (World.start _) ms = some w) => Variants.live_X (mde := mde) (N := N) L law (du _) pv.n pv.win ev
    ⟨nc_sym _ _, ev.num, hP⟩ r hg (fun _ => Variants.tmp_sym _ hP (run_inv r)) (Subset.refl _)
  obtain ⟨ms, w, qt, r, z⟩ := order_lostQ (cn := fun p : Plan Term => p.q.hd.coin) rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ ch _ _ _ _ _ z e => by
      obtain ⟨_, e, _⟩ := L.inv e
      obtain ⟨_, _, _, _, q, _⟩ := prove_mem e
      exact ⟨_, congrArg (fun b : Blk Term => b.flatten.map Prod.fst) ((L.mk1 ch ch z.1).1.trans (congrArg ([·]) q)), rfl⟩)
    (forall_mem_cons.2 ⟨lv _ _ (by decide), forall_mem_cons.2 ⟨fun _ _ r => X.no_win (N := N) L.like ⟨nc_sym _ _, ev.num, hP⟩ (Subset.refl _) (run_inv r) ev _ _ (by decide),
      forall_mem_singleton.2 (lv _ _ (by decide))⟩⟩)
    (fun _ _ _ _ _ r f hn hy => Variants.swept (N := N) L law (du _) ev pv.n pv.win ⟨nc_sym _ _, ev.num, hP⟩ (run_inv r) f (subset_append_left _ _) hn hy (subset_append_right _ _))
    (fun w _ _ x _ _ _ i hx ne nb ⟨a, ma, ea⟩ e => Option.eq_none_iff_forall_ne_some.2 fun tb ru => by
      obtain ⟨_, _, _, _, _, _, _, _, B⟩ := Variants.plan_built L hP i hx
      refine Bool.eq_false_iff.1 (need _ w _ _ _ _ _ _ _ _ _ _ _ _ B.ok e ru) (any_eq_true.2 ⟨a, ma, ?_⟩)
      rw [(B.au.resolve_right fun g => ne g.1).2.2, ← ea]
      exact Bool.and_eq_true_iff.2 ⟨by simpa [ea] using nb, beq_iff_eq.2 rfl⟩) rfl h
  exact nomatch z.symm.trans (k _ _ _ ms w ord qt r)
theorem viewsQ [SvOrd] [Flo P Hs] (hP : P.Ok) (pv : P.Live) (law : Law symOps P Hs) (du : ∀ ok, Decl law ok)
    (h : (ready (Nd.kind P Hs em cap) mde && ready (BuiltSlotGames.kind P Hs em) mde) = true) :
    ¬ QuietG (node P Hs em cap) mde .order ∧ ¬ QuietG (nodeS P Hs em) mde .order := have h := Bool.and_eq_true_iff.1 h
  ⟨lost_Q (Y := Nd.kind P Hs em cap) (Variants.lvV.prof cap) hP pv law du (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ b e ru => by
      obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e1
      obtain ⟨_, _, m, u⟩ := has_S hP b e'
      obtain ⟨s, r, k⟩ := runs_own ru _ _ (mem_filter.2 ⟨m, rfl⟩)
      obtain ⟨_, rfl⟩ := u s r; exact freeSig k) h.1,
   lost_Q (Y := BuiltSlotGames.kind P Hs em) Variants.lvL hP pv law du (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ b e ru => by
      obtain ⟨_, e', rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨_, _, m, u⟩ := has_S hP b e'
      obtain ⟨s, r, k⟩ := runs_own ru _ _ (mem_filter.2 ⟨m, rfl⟩)
      obtain ⟨_, rfl⟩ := u s r; exact freeSig k) h.2⟩
theorem deleg_ofQ {mde} (hv : P.vt.on = false) (nf : ∀ a b, sec (Hs.Nf (val symOps) a b) = false) (rp : LedgerRules.Solo (node P Hs em cap) mde .reprove)
    (t : (run env (World.start _) (depositMoves (node P Hs em cap Term symOps))).any (readyD (fun p => p) mde) = true) :
    ¬ QuietG (node P Hs em cap) mde .delegAll := fun h => by
  obtain ⟨w, r, t⟩ := (Option.any_eq_true _ _).1 t
  simp only [readyD, Bool.and_eq_true, Option.any_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_iff, bne_iff_ne] at t
  obtain ⟨⟨f, t0⟩, x, hx, ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, c, hc, z, mz, sz⟩ := t
  have hn : w.nodes[0]? = some _ := pre_get (run_ok inv_start r).1.le.nodes rfl
  have won : ∀ g, winAt env w 0 _ g = true → win mde env w g = true := fun g a => Bool.and_eq_true_iff.2
    ⟨by rw [f, (fair_fair0 f).1]; simp, List.any_eq_true.2 ⟨(_, 0), List.mem_zipIdx_iff_getElem?.2 hn, a⟩⟩
  cases e : (step env w (.prove 0 0 0 x.req.cap 0 [])).bind fun w' => tryMine env w' 0 [w.packs.length] with
  | none =>
    refine Bool.eq_false_iff.1 (rp _ _ _ _ w ord r) (won _ (List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx, ?_⟩))
    have d : 0 ∈ diskIds w x.p := by simp [diskIds]
    simp only [t1, t2, t3, t4, t5, hn, bne_iff_ne.2 t6, List.zipIdx_cons, List.zipIdx_nil, List.any_cons, List.any_nil, List.all_nil,
      List.map_nil, Option.any_some, beq_self_eq_true, Bool.not_false, Bool.or_true, Bool.true_or, Bool.and_self, Bool.true_and,
      Bool.or_false]
    exact List.any_eq_true.2 ⟨0, d, by rw [e]; rfl⟩
  | some b =>
    obtain ⟨x', k, _, _, _, a, _, ⟨st, _, _, pr, _⟩, _⟩ := (prove_mine hn rfl hn).1 e
    cases hx.symm.trans a
    obtain ⟨_, p1, q⟩ := Option.map_eq_some_iff.1 pr
    obtain ⟨y, pr', rfl⟩ := Option.map_eq_some_iff.1 p1
    cases q
    obtain ⟨cs, hc⟩ := List.head?_eq_some_iff.1 hc
    obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil (List.isEmpty_eq_false_iff.1 t8)
    obtain ⟨s, v, m, bl⟩ := prove_s pr' hc hu
    refine Bool.eq_false_iff.1 (h _ _ _ _ w ord rfl r) (won _ (List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx,
      Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨t1, t2⟩, Bool.or_eq_true_iff.2 (.inr ((Option.any_eq_true _ _).2
        ⟨_, pr, List.any_eq_true.2 ⟨_, m, (Bool.not_eq_true' _).mpr (Bool.and_eq_false_iff.2 (.inl (Bool.eq_false_iff.2 fun g => ?_)))⟩⟩))⟩⟩))
    have op : Key.Open symOps P Hs (sec · = false) := ⟨fun _ _ t => sec_tag ⟨t.2.1, t.2.2.1⟩,
      fun _ _ => by unfold sec; split <;> first | rfl | (rename_i e; cases e), fun _ _ _ => rfl, fun _ => rfl, nf,
      fun on => nomatch hv.symm.trans on⟩
    refine Bool.eq_false_iff.1 (sec_known (all_app (all_app (job (low := fun _ => 0) (ss := []) op hv t7 fun _ => rfl) fun _ m => absurd m List.not_mem_nil)
      (List.forall_mem_map.2 fun i _ => ?_)) (can_iff.1 g z ?_)) sz
    · show sec (.coin (3 * w.t) i) = false
      unfold sec; split <;> first | rfl | (rename_i e; injection e; try omega)
    · show z ∈ (dWit (.s v)).words
      have : (dWit (.s v)).Cl (· ∈ (dWit (.s v)).words) := fun _ => id
      generalize (dWit (.s v)).words = l at this ⊢
      unfold dWit at this; open Key in cl_simp at this
      exact this.2.1 z (bl ▸ mz)

theorem delegSQ [SvOrd] {mde} (hv : P.vt.on = false) (nf : ∀ a b, sec (Hs.Nf (val symOps) a b) = false) (rp : LedgerRules.Solo (nodeS P Hs em) mde .reprove)
    (t : (run env (World.start _) (depositMoves (nodeS P Hs em Term symOps))).any (readyD (fun p => p) mde) = true) :
    ¬ QuietG (nodeS P Hs em) mde .delegAll := fun h => by
  obtain ⟨w, r, t⟩ := (Option.any_eq_true _ _).1 t
  simp only [readyD, Bool.and_eq_true, Option.any_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_iff, bne_iff_ne] at t
  obtain ⟨⟨f, t0⟩, x, hx, ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, c, hc, z, mz, sz⟩ := t
  have hn : w.nodes[0]? = some _ := pre_get (run_ok inv_start r).1.le.nodes rfl
  have won : ∀ g, winAt env w 0 _ g = true → win mde env w g = true := fun g a => Bool.and_eq_true_iff.2
    ⟨by rw [f, (fair_fair0 f).1]; simp, List.any_eq_true.2 ⟨(_, 0), List.mem_zipIdx_iff_getElem?.2 hn, a⟩⟩
  cases e : (step env w (.prove 0 0 0 x.req.cap 0 [])).bind fun w' => tryMine env w' 0 [w.packs.length] with
  | none =>
    refine Bool.eq_false_iff.1 (rp _ _ _ _ w ord r) (won _ (List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx, ?_⟩))
    have d : 0 ∈ diskIds w x.p := by simp [diskIds]
    simp only [t1, t2, t3, t4, t5, hn, bne_iff_ne.2 t6, List.zipIdx_cons, List.zipIdx_nil, List.any_cons, List.any_nil, List.all_nil,
      List.map_nil, Option.any_some, beq_self_eq_true, Bool.not_false, Bool.or_true, Bool.true_or, Bool.and_self, Bool.true_and,
      Bool.or_false]
    exact List.any_eq_true.2 ⟨0, d, by rw [e]; rfl⟩
  | some b =>
    obtain ⟨x', k, _, _, _, a, _, ⟨st, _, _, pr, _⟩, _⟩ := (prove_mine hn rfl hn).1 e
    cases hx.symm.trans a
    obtain ⟨y, pr', q⟩ := Option.map_eq_some_iff.1 pr
    cases q
    obtain ⟨cs, hc⟩ := List.head?_eq_some_iff.1 hc
    obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil (List.isEmpty_eq_false_iff.1 t8)
    obtain ⟨s, v, m, bl⟩ := prove_s pr' hc hu
    refine Bool.eq_false_iff.1 (h _ _ _ _ w ord rfl r) (won _ (List.any_eq_true.2 ⟨(x, 0), mem_planL.2 hx,
      Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨t1, t2⟩, Bool.or_eq_true_iff.2 (.inr ((Option.any_eq_true _ _).2
        ⟨_, pr, List.any_eq_true.2 ⟨_, m, (Bool.not_eq_true' _).mpr (Bool.and_eq_false_iff.2 (.inl (Bool.eq_false_iff.2 fun g => ?_)))⟩⟩))⟩⟩))
    have op : Key.Open symOps P Hs (sec · = false) := ⟨fun _ _ t => sec_tag ⟨t.2.1, t.2.2.1⟩,
      fun _ _ => by unfold sec; split <;> first | rfl | (rename_i e; cases e), fun _ _ _ => rfl, fun _ => rfl, nf,
      fun on => nomatch hv.symm.trans on⟩
    refine Bool.eq_false_iff.1 (sec_known (all_app (all_app (job (low := fun _ => 0) (ss := []) op hv t7 fun _ => rfl) fun _ m => absurd m List.not_mem_nil)
      (List.forall_mem_map.2 fun i _ => ?_)) (can_iff.1 g z ?_)) sz
    · show sec (.coin (3 * w.t) i) = false
      unfold sec; split <;> first | rfl | (rename_i e; injection e; try omega)
    · show z ∈ (dWit (.s v)).words
      have : (dWit (.s v)).Cl (· ∈ (dWit (.s v)).words) := fun _ => id
      generalize (dWit (.s v)).words = l at this ⊢
      unfold dWit at this; open Key in cl_simp at this
      exact this.2.1 z (bl ▸ mz)

end LedgerRules.ChainCircuits.Late
namespace LedgerRules.ChainCircuits.Fast
open Safe List
variable {c : Core Term}
theorem lose_readQ {pc} (h : lose c pc = true) (mde) : ∃ w, run env (World.start c) (scr 15) = some w ∧ win mde env w .agg = true ∧ wonAgg (upTo pc 16) mde env w = true := by
  obtain ⟨w, r, h⟩ := (Option.any_eq_true _ _).1 h
  refine ⟨w, r, (agg_eq ..).trans (won_of (t := 1) (u := 17) (v := 15) ?_ mde), won_of h mde⟩
  simp only [pair, Option.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  obtain ⟨n, hn, k, hk, k', hk', a, dp, e, f⟩ := h
  exact ⟨n, hn, k, hk, k', hk', a, dp, e, Bool.eq_false_iff.2 fun g => Bool.eq_false_iff.1 f (ok_mono (fun _ _ s => Bool.or_eq_true_iff.2 (.inl s)) g)⟩
theorem lost_ofQ {P Hs em} (law : Law symOps P Hs) (h : lose (fastN P Hs em) parts = true) (mde) : ¬ QuietG (node P Hs em none) mde .agg := fun q => by
  unfold fastN at h; rw [srt_eq, Rf_eq _ P Hs law] at h
  obtain ⟨w, r, a, -⟩ := lose_readQ (c := node P Hs em none Term symOps) h mde
  exact Bool.eq_false_iff.1 (q _ _ _ _ w ord (by kernel_rfl) r) a
end LedgerRules.ChainCircuits.Fast
