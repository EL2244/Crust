import LedgerRules.ServiceNoteAging
/-! The start of the trace, from the games that are met: a pressed deposit is mined (reprove), agrees with its display (authority), is credited (receive). -/
set_option linter.unusedSectionVars false
namespace LedgerRules
open List
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {mde : Mode} {w v : World c}
theorem prove_ev' {r d t f dp} (h : step E w (.prove r d t f dp []) = some v) : ∃ a b e ok, v.ev = .prove a r f t b e [] ok :: w.ev := by
  iterate 4 replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  dsimp only at h
  generalize e : (Option.filter _ _ >>= _ : Option (World c × PackRec c)) = res at h
  cases h
  cases res with
  | none => exact ⟨_, _, _, _, rfl⟩
  | some y =>
    iterate 5 replace e := bind_some e; obtain ⟨_, -, e⟩ := e
    cases e; exact ⟨_, _, _, _, rfl⟩
def Ev.calm : Ev → Bool | .plan .. | .deliver .. => false | _ => true
theorem fair_keep {l} (ev : v.ev = l ++ w.ev) (q : l.all Ev.calm = true) (pl : v.plans = w.plans) (sd : w.planL.all (·.1.seeds.isEmpty) = true)
    (nd : ∀ n ∈ v.nodes, n.chain.length ≤ 1) (h : fair mde w = true) : fair mde v = true := by
  have s : ∀ n, seedsOn v n = [] := fun n => flatMap_eq_nil_iff.2 fun _ _ => flatMap_eq_nil_iff.2 fun y m =>
    isEmpty_iff.1 (all_eq_true.1 sd y (by have := (mem_filter.1 m).1; rwa [World.planL, pl] at this))
  simp only [fair, fair0, taped, ev, s, all_append, any_append, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h ⊢
  refine ⟨⟨⟨all_eq_true.2 fun e m => ?_, h.1.1⟩, h.1.2.imp id fun z => ⟨⟨any_eq_false.2 fun e m => ?_, z.1⟩, by simp⟩⟩,
    all_eq_true.2 fun n m => decide_eq_true (by have := nd n m; omega)⟩ <;> have := all_eq_true.1 q e m <;> cases e <;> first | rfl | exact Bool.false_ne_true | cases this
variable (E mde) in
/-- read off the run after plan, join, press -/
def primed (cn : c.Plan → Nat) (w : World c) : Bool := fair mde w && fair .any w && w.nodes.length == 1 && w.planL.all (·.1.seeds.isEmpty) && w.bad.isEmpty &&
  (w.plan? 0).any fun x => x.alone && x.txid.isSome && !(approval x).isEmpty && due E w x ⟨[0], [], c.init, [], true⟩ && x.req.ins.isEmpty && x.req.ext.coin != 0 &&
    cn x.plan % 2 == 1 && x.txid.all (fun i => (planOf w i).isSome) &&
    (noteAt w (.out 0 0)).any fun m => c.value m > 0 && (acctOf c E (c.owner m)).isSome && w.presses.all (·.2.outs.contains m)
theorem aged_start {cn} (wt : c.wait = 0) (acc : ∀ k d ch b b' y, (c.accept k d ch b y).1 = (c.accept k d ch b' y).1)
    (one : ∀ ks dk ch pl ss f dp co z, c.prove ks dk ch pl ss [] f dp co = some z → ∃ t, c.txs (c.mkBlk ch [z.1]) = [t] ∧ (c.head t).ext.coin = cn pl)
    (met : ∀ g ∈ [Game.reprove, .authority, .receive], ∀ ms w, run E (World.start c) ms = some w → win .any E w g = false)
    {ms} (t : (run E (World.start c) ms).any (primed E mde cn) = true) : ∃ ms, (run E (World.start c) ms).any (aged mde · 1) = true := by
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
  refine ⟨ms ++ [.prove 0 0 0 x.req.cap 0 [], .mine 0 [w.packs.length]] ++ [.credit a (.out 0 0) 0 1], (Option.any_eq_true ..).2 ⟨z, by
    unfold run at r2 ⊢; rw [foldlM_append, r2]; simp [s3], Bool.and_eq_true_iff.2 ⟨fair_keep (l := [_, _, _]) (by rw [z5, ev, v1]; rfl) rfl
      (z2.trans (S.plans.trans e5)) sd (z1 ▸ sh) f, any_eq_true.2 ⟨(b, 1), mem_zipIdx_iff_getElem?.2 (z1 ▸ hb), ?_⟩⟩⟩⟩
  simp [cl, pa, xe, held, z3, z4, bu, vm, af]
end LedgerRules
