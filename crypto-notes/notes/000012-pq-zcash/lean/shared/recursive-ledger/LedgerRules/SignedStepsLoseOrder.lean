import LedgerRules.ServiceTraceStart
/-! A core whose proof steps need the signature loses order: a deposit is mined and credited, swept, and the sweep's plan is late. -/
set_option linter.unusedSectionVars false
namespace LedgerRules
open List
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {mde : Mode} {w v : World c}
theorem held_start {cn} (wt : c.wait = 0) (acc : ∀ k d ch b b' y, (c.accept k d ch b y).1 = (c.accept k d ch b' y).1)
    (one : ∀ ks dk ch pl ss f dp co z, c.prove ks dk ch pl ss [] f dp co = some z → ∃ t, c.txs (c.mkBlk ch [z.1]) = [t] ∧ (c.head t).ext.coin = cn pl)
    (met : ∀ g ∈ [Game.reprove, .authority, .receive], ∀ ms w, run E (World.start c) ms = some w → win .any E w g = false)
    {ms} (t : (run E (World.start c) ms).any (fun w => primed E mde cn w && (noteAt w (.out 0 0)).all (c.value · ≤ 9)) = true) :
    ∃ ms z b a m, run E (World.start c) ms = some z ∧ fair mde z = true ∧ z.nodes[1]? = some b ∧ (a, m, 1) ∈ held z b ∧ noteAt z (.out 0 0) = some m ∧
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
  refine ⟨ms ++ [.prove 0 0 0 x.req.cap 0 [], .mine 0 [w.packs.length]] ++ [.credit a (.out 0 0) 0 1], z, b, a, m, by
    unfold run at r2 ⊢; rw [foldlM_append, r2]; simp [s3], fair_keep (l := [_, _, _]) (by rw [z5, ev, v1]; rfl) rfl pz sd (z1 ▸ sh) f, z1 ▸ hb,
    by simp [pa, held, z3, z4, bu, vm, af], by rw [← nt]; simp only [noteAt, World.plan?, z2], by simpa [hm] using v9, by rw [← sd, World.planL, pz]; rfl, z1 ▸ sh⟩
def Unseeded (w : World c) : Prop := ∀ x, some x ∈ w.plans → x.seeds = []
theorem plan_ev {p d t a j u k} (h : step E w (.plan p d t { ins := [(a, j)], outs := [], pub := u, cap := 0, chg := k } 0) = some v) :
    ∃ r b l ok, v.ev = .plan r p t [(a, j)] [] u 0 b 0 0 {} l 0 ok :: w.ev := by
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  replace h := bind_some h; obtain ⟨_, ⟨⟩, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  dsimp only at h
  split at h
  · cases h; exact ⟨_, _, _, _, rfl⟩
  · split at h <;> cases h <;> exact ⟨_, _, _, _, rfl⟩
theorem join_seeds {r} (h : step E w (.join r [] [] []) = some v) (u : Unseeded w) : Unseeded v := by
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  dsimp only at h
  generalize hw : List.foldl _ w _ = w1 at h
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ w
  cases h
  refine fun x m => (mem_or_eq_of_mem_set m).elim (u x) fun e => ?_
  obtain ⟨y, a, e⟩ := bind_some e.symm
  obtain ⟨_, _, e⟩ := bind_some e
  obtain ⟨_, _, e⟩ := bind_some e
  cases e; exact u y (mem_of_getElem? (Option.join_eq_some_iff.1 a))
theorem press_seeds {r} (h : step E w (.press r []) = some v) (u : Unseeded w) : Unseeded v ∧ ∃ ok, v.ev = .press r [] ok :: w.ev := by
  rw [step] at h
  split at h; · cases h
  cases h
  split; · exact ⟨u, _, rfl⟩
  rename_i y a
  dsimp only
  split; · exact ⟨u, _, rfl⟩
  refine ⟨fun x m => (mem_or_eq_of_mem_set m).elim (u x) fun e => ?_, _, rfl⟩
  cases e; exact u y (mem_of_getElem? (Option.join_eq_some_iff.1 (Option.filter_eq_some_iff.1 a).1))
variable (E) in
/-- the steps that late keeps -/
def unbare (q : c.SReq) : Step c.Fact c.Wit c.Op → Bool
  | .own f x => !(c.bare f && (c.R f x).any (·.length ≤ 1) && can E (c.docSReq q).words (.cons (c.docFact f) (c.docWit x)))
  | _ => true
theorem order_lost {cn} (wt : c.wait = 0) (acc : ∀ k d ch b b' y, (c.accept k d ch b y).1 = (c.accept k d ch b' y).1)
    (one : ∀ ks dk ch pl ss f dp co z, c.prove ks dk ch pl ss [] f dp co = some z → ∃ t, c.txs (c.mkBlk ch [z.1]) = [t] ∧ (c.head t).ext.coin = cn pl)
    (met : ∀ g ∈ [Game.reprove, .authority, .receive], ∀ ms w, run E (World.start c) ms = some w → win .any E w g = false)
    (sw : ∀ ms (w : World c) t n y, run E (World.start c) ms = some w → fair mde w = true → w.nodes[t]? = some n → y ∈ held w n → sweep E w y.1 y.2.1 t 0 = true)
    (need : ∀ (w : World c) G r x ch co z, Inv E w G → w.plan? r = some x → x.req.ins ≠ [] → x.p ∉ w.bad → (∃ a ∈ E.accts, a.1 = x.p) →
      c.prove (keys c E x.p) c.disk0 ch x.plan x.sigs [] 0 0 co = some z → runSteps E w none [] [] (z.2.1.filter (unbare E (c.sreq x.plan x.p))) = none)
    {ms} (t : (run E (World.start c) ms).any (fun w => primed E mde cn w && (noteAt w (.out 0 0)).all (c.value · ≤ 9)) = true) :
    ∃ ms w, run E (World.start c) ms = some w ∧ win mde E w .order = true := by
  obtain ⟨ms, w, n, a, m, r, f, hn, hy, nt, v9, sd, sh⟩ := held_start wt acc one met t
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
  refine ⟨ms ++ [_, _, _], v3, by unfold run at r ⊢; simp only [foldlM_append, r, foldlM_cons, foldlM_nil, Option.bind_eq_bind, Option.bind_some]; rw [s1, Option.bind_some, s2, Option.bind_some, s3]; rfl,
    Bool.and_eq_true_iff.2 ⟨?_, any_eq_true.2 ⟨(n, 1), mem_zipIdx_iff_getElem?.2 (nd ▸ hn), Bool.or_eq_true_iff.2 (.inr (any_eq_true.2
      ⟨_, mem_planL.2 h3, Bool.and_eq_true_iff.2 ⟨rfl, (Option.any_eq_true ..).2 ⟨_, t3 ▸ u4, Bool.and_eq_true_iff.2 ⟨?_, ?_⟩⟩⟩⟩))⟩⟩⟩
  · have s : ∀ n, seedsOn v3 n = [] := fun n => flatMap_eq_nil_iff.2 fun _ _ => flatMap_eq_nil_iff.2 fun y m =>
      us _ (mem_of_getElem? (Option.join_eq_some_iff.1 (mem_planL.1 (mem_filter.1 m).1)))
    show fair mde v3 = true
    cases e2 <;> try cases j2
    simp only [fair, fair0, taped, e3, ev2, e1, nd, s, all_cons, any_cons, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at f ⊢
    refine ⟨⟨⟨trivial, trivial, by simp; omega, f.1.1⟩, f.1.2.imp id fun z => ⟨⟨trivial, trivial, rfl, z.1⟩, by simp⟩⟩, f.2⟩
  · rw [runSteps_congr (w := w.signed a.1 D ss) b3 (by rw [l3, l2, l1]; rfl)]; exact Option.isSome_iff_exists.2 ⟨_, u5⟩
  · exact Option.isNone_iff_eq_none.2 (Eq.trans (congrArg (fun g => runSteps E v3 none [] [] (filter g s0)) (funext fun s => by cases s <;> rfl))
      (need v3 _ _ _ _ _ _ i3 h3 nofun (b3 ▸ cr.2.1.1.1) ⟨a, ha, rfl⟩ u4))
theorem runs_own {held} : ∀ {st : Steps c} {tab tb}, runSteps E w none held tab st = some tb → ∀ f x, .own f x ∈ st →
    ∃ s, c.R f x = some s ∧ s.all (sigOk E w held) = true
  | .own _ _ :: _, _, _, h, f, x, m => by
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨s, e, h⟩ := bind_some h; obtain ⟨_, g, h⟩ := bind_some h
    rcases mem_cons.1 m with q | m
    · cases q; exact ⟨s, e, guard_some.1 g⟩
    · exact runs_own h f x m
  | .via _ _ :: _, _, _, h, f, x, m => by
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨⟨_, _⟩, _, h⟩ := bind_some h
    obtain ⟨_, _, h⟩ := bind_some h; obtain ⟨_, _, h⟩ := bind_some h
    exact runs_own h f x ((mem_cons.1 m).resolve_left nofun)
theorem runs_owns {held} : ∀ {st : Steps c} (tab), (∀ y ∈ st, ∃ f x s, y = .own f x ∧ c.R f x = some s ∧ s.all (sigOk E w held) = true) →
    (runSteps E w none held tab st).isNone = false
  | [], _, _ => rfl
  | _ :: r, tab, k => by
    obtain ⟨f, x, s, rfl, a, b⟩ := k _ (.head _)
    simpa [runSteps, a, guard, all_eq_true.1 b, b] using runs_owns ((f, x) :: tab) fun y m => k y (.tail _ m)
end LedgerRules
