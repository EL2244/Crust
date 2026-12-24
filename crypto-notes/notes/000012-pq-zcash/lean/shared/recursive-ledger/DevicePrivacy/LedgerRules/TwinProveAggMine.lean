import DevicePrivacy.LedgerRules.TwinRequestsOrders
import DevicePrivacy.LedgerRules.PrivacyRunDetermined
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Twins: prove, agg, mine. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Criterion.TwoOrders
open List
variable {W : Type} [DecidableEq W] {c : Core W}
/-- facts of every reachable world: node chains satisfy Ok, txs of honest packs have plans, each node's executed txids are distinct, proofs of plans own their claims -/
structure FineReach (E : Env W) (Ok : List c.Blk → Prop) (w : World c) : Prop where
  ok : ∀ n ∈ w.nodes, Ok n.chain
  pl : ∀ k, some k ∈ w.packs → k.hon = true → ∀ x ∈ c.packTxs k.pack, (planOf w (c.head x).txid).isSome = true
  tn : ∀ n ∈ w.nodes, (n.exec.map (·.head.txid)).Nodup
  cov : ∀ r x d ch hs f dp co z, w.plan? r = some x → c.prove (keys c E x.p) d ch x.plan x.sigs hs f dp co = some z →
    ∀ g ∈ (c.claims z.1).1, ∃ y, .own g y ∈ z.2.1
theorem extend_inv {E : Env W} {w : World c} {tip b tab held packs hon z} (e : btry E w tip b tab held packs hon = some z) :
    ∃ n st fs ss tb, w.nodes[tip]? = some n ∧ c.apply n.st b = some (st, fs, ss) ∧ z = (mkN w n b st tb, tb, ss) := by
  obtain ⟨n, a, e⟩ := bind_some (ite_some e).2; obtain ⟨⟨st, fs, ss⟩, p, e⟩ := bind_some e
  obtain ⟨tb, _, e⟩ := bind_some e; obtain ⟨_, _, e⟩ := bind_some e; cases e
  exact ⟨n, st, fs, ss, tb, a, p, rfl⟩
theorem plan_inj {w : World c} {a b} (s : (planOf w a).isSome = true) (e : planOf w a = planOf w b) : a = b := by
  obtain ⟨r, a1⟩ := Option.isSome_iff_exists.1 s
  have id : ∀ {j}, planOf w j = some r → (w.plans[r]?).any (·.any (·.id == some j)) = true := fun a => by
    obtain ⟨lt, p, _⟩ := findIdx?_eq_some_iff_getElem.1 a; rw [getElem?_eq_getElem lt]; exact p
  have e1 := id a1; have e2 := id (e.symm.trans a1)
  revert e1 e2; rcases w.plans[r]? with _ | _ | p <;> simp; intro a b; exact Option.some.inj (a.symm.trans b)
variable {F F' : Alt c} {w : World (alt c F)} {X : Loose (alt c F')} {E : Env W} {l : W → W → Bool} {Ok Ok' : List c.Blk → Prop}
  {G : Ghost (alt c F)} {G' : Ghost (alt c F')} (t : Lo w X)
include t
theorem Lo.verOf (x) : verOf (put w X) x = verOf w x := by
  have : F2 (fun a b => Kpair a.1 b.1 ∧ b.2 = a.2) w.packL (put w X).packL := by
    have := t.packs.zipIdx 0
    unfold World.packL; show F2 _ _ (X.packs.zipIdx.filterMap _)
    generalize w.packs.zipIdx = a at this; generalize X.packs.zipIdx = b at this
    induction this with
    | nil => exact .nil
    | @cons a b _ _ r _ i =>
      obtain ⟨a, _⟩ := a; obtain ⟨b, _⟩ := b; obtain ⟨r, e⟩ := r; cases e
      cases r with | none => exact i | some r => exact .cons ⟨r, rfl⟩ i
  unfold LedgerRules.verOf
  generalize w.packL = a at this; generalize (put w X).packL = b at this
  induction this with
  | nil => rfl
  | @cons a b _ _ r _ i =>
    rw [find?_cons, find?_cons, r.1.plan]
    cases e : a.1.plan.isSome with
    | false => exact i
    | true =>
      erw [r.1.eq e]
      cases (c.packTxs a.1.pack).any fun y => c.docTx y == c.docTx x with
      | false => exact i | true => exact congrArg some r.2
variable (h : Blind2 F F' Ok Ok') (i : Inv E w G) (i' : Inv (reE E l) (put w X) G') (f : FineReach (c := alt c F) E Ok w)
  (f' : FineReach (c := alt c F') (reE E l) Ok' (put w X))
include h
omit t in
theorem held0 {A : Alt c} (ks : List (PackRec (alt c A))) (p) : (ks.flatMap fun k => (c.claims k.pack).2.filter p) = [] :=
  flatMap_eq_nil_iff.2 fun k _ => by rw [h.claims]; rfl
theorem t_agg (a tip op args) : GoalAlt E l w X (.agg a tip op args) := (t.node tip).bind fun n n' _ _ _ => OR.guard .rfl fun _ => by
  refine .some fun v => ?_
  revert v
  generalize ha : (mapM (m := Option) _ args >>= _ : Option (PackRec (alt c F))) = x
  generalize hb : (mapM (m := Option) _ args >>= _ : Option (PackRec (alt c F'))) = y
  intro v; have v : y.isSome = x.isSome := Option.some.inj v
  have : OR Kpair x y := by
    rcases x with _ | k <;> rcases y with _ | k' <;> cases v; exact .none
    obtain ⟨ks, u, ha⟩ := bind_some ha; obtain ⟨ks', u', hb⟩ := bind_some hb
    obtain ⟨_, e, q⟩ := (t.packs? args).left u; cases e.symm.trans u'
    cases op <;> (
      obtain ⟨_, _, ha⟩ := bind_some ha; obtain ⟨_, g, ha⟩ := bind_some ha; nx ha; nx ha; cases ha
      obtain ⟨_, _, hb⟩ := bind_some hb; obtain ⟨_, g', hb⟩ := bind_some hb; nx hb; nx hb; cases hb
      exact .some ⟨h.agg (q.map fun _ _ _ _ r => r.txs) g g', rfl, nofun, all_eq_true.2 fun k m => let ⟨_, _, r⟩ := q.left m; r.hon⟩)
  refine SimPut.emit ?_ (by rw [v]; exact congrArg (Ev.agg · _ _ _ _ _) t.plen) (fun _ => rfl) nofun (congrArg some v)
  rw [t.plen]; exact .of rfl t.nodes (t.packs.snoc this) t.inbox t.view
include i i' f f'
theorem t_prove (r d tip fee dp help) : GoalAlt E l w X (.prove r d tip fee dp help) := (t.node tip).bind fun n n' e e' nr => by
  rw [nr.path]; refine OR.same fun an _ => (t.node an).bind fun na na' _ _ ar => OR.guard .rfl fun _ => .some ?_
  rw [show tagEpoch (alt c F') na' = tagEpoch (alt c F) na by unfold tagEpoch; rw [ar.len]]
  generalize ha : (Option.filter _ (w.plan? r) >>= _ : Option (World (alt c F) × PackRec (alt c F))) = a
  generalize hb : (Option.filter _ ((put w _).plan? r) >>= _ : Option (World (alt c F') × PackRec (alt c F'))) = b
  have : OR (fun x y => SimPut x.1 y.1 ∧ Kpair x.2 y.2) a b := by
    subst ha hb
    refine OR.img (put_filter (w := w) (X := X) r (·.txid.isSome)) fun x ex => ?_
    refine (t.packs? help).bind fun hs hs' u u' q => ?_
    have ex := (Option.filter_eq_some_iff.1 ex).1
    refine (h.prove (f.ok n (mem_of_getElem? e)) (f'.ok n' (mem_of_getElem? e')) nr.cr (keys c E x.p) (diskOf w x.p d).1 (diskOf (put w X) x.p d).1 x.plan x.sigs
      (hs.map (·.pack)) (hs'.map (·.pack)) fee dp (E.coin w.t)).bind fun ⟨y, st, _⟩ ⟨y', st', _⟩ g g' ⟨p1, p3⟩ => ?_
    dsimp only; erw [held0 h hs, held0 h hs']
    have z : st'.map (fun s => (stepF (reE E l) (put w X) none (x.sigs ++ []) [] s).isSome) = st.map fun s => (stepF E w none (x.sigs ++ []) [] s).isSome :=
      p3.map_eq fun _ _ _ _ ⟨_, _, _, _, a, b, z⟩ => by
        subst a b; simp only [stepF]; erw [z]
        exact (fun (b : Bool) x y => by cases b <;> rfl : ∀ (b : Bool) (x y : c.Fact), (if b then some x else none).isSome = (if b then some y else none).isSome) _ _ _
    have z : (∃ s ∈ st', stepF (reE E l) (put w X) none (x.sigs ++ []) [] s = none) ↔ ∃ s ∈ st, stepF E w none (x.sigs ++ []) [] s = none := by
      have := congrArg (false ∈ ·) z; simpa only [mem_map, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, eq_iff_iff] using this
    refine OR.bind (R := fun _ _ => True) ?_ fun tb tb' a a' _ => ?_
    · rcases run_ind h.law.1 (stepF E w none (x.sigs ++ []) []) ((valid_of i (diskOf_wits (p := x.p) (d := d))).app (tabs_clm i (mapM_pack u)).2)
          (st := st) (fun s m _ _ => by obtain ⟨_, _, _, _, _, _, rfl, _⟩ := p3.left m; rfl) with ⟨a, b⟩ | ⟨_, a, _, b, _⟩ <;>
        rcases run_ind h.law.2 (stepF (reE E l) (put w X) none (x.sigs ++ []) []) ((valid_of i' (diskOf_wits (p := x.p) (d := d))).app (tabs_clm i' (mapM_pack u')).2)
          (st := st') (fun s m _ _ => by obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := p3.flip.left m; rfl) with ⟨a', b'⟩ | ⟨_, a', _, b', _⟩ <;> erw [a, a']
      · exact .none
      · obtain ⟨s, m, k⟩ := z.2 b; exact absurd k (b' s m)
      · obtain ⟨s, m, k⟩ := z.1 b'; exact absurd k (b s m)
      · exact .some trivial
    obtain ⟨cl, k⟩ := Option.isSome_iff_exists.1 (restrict_iff.2 fun j m => let ⟨_, s⟩ := f.cov _ _ _ _ _ _ _ _ _ ex g j m; mem_map_of_mem ((runSteps_own a).2 _ _ s))
    obtain ⟨cl', k'⟩ := Option.isSome_iff_exists.1 (restrict_iff.2 fun j m =>
      let ⟨_, s⟩ := f'.cov r (reP F' x) _ _ _ _ _ _ _ (by rw [put_plan, ex]; rfl) g' j m; mem_map_of_mem ((runSteps_own a').2 _ _ s))
    erw [k, k']; exact .some ⟨lo t, .of_eq p1.symm, rfl, fun _ => p1, rfl⟩
  rw [t.plen]
  cases this with
  | none => exact SimPut.emit (by exact .of rfl t.nodes (t.packs.snoc .none) t.inbox t.view)
  | @some x y z =>
    obtain ⟨x, k⟩ := x; obtain ⟨y, k'⟩ := y; obtain ⟨⟨Y, rfl, u⟩, p⟩ := z
    exact SimPut.emit (by exact .of rfl u.nodes (t.packs.snoc (.some p)) u.inbox u.view)
theorem t_mine (tip vs) (tn : ∀ v, step E w (.mine tip vs) = some v → ∀ n ∈ v.nodes, (n.exec.map (·.head.txid)).Nodup) :
    GoalAlt E l w X (.mine tip vs) := (t.node tip).bind fun n n' e e' nr => OR.guard .rfl fun mx => by
  have := t.packs? vs
  have ne : nextEpoch (alt c F') n' = nextEpoch (alt c F) n := by unfold nextEpoch; rw [nr.len]
  generalize u : vs.mapM w.pack? = a at this; generalize u' : mapM (m := Option) _ vs = a' at this
  cases this with
  | none => exact .some (t.sim.emit (by rw [ne]))
  | @some ks ks' q =>
    refine .some ?_
    replace tn := tn (addBlock E w tip (F.mkBlk n.chain (ks.map (·.pack))) (ks.flatMap (·.tab)) _ vs true) (by
      show (w.nodes[tip]? >>= _) = _; rw [e]; show ((guard (mixOk w vs = true) : Option Unit) >>= _) = _; rw [(guard_some (u := ())).2 mx, u]; rfl)
    have tp : c.txs (F.mkBlk n.chain (ks.map (·.pack))) ~ c.txs (F'.mkBlk n'.chain (ks'.map (·.pack))) := by
      refine ((h.blk ..).1.trans ?_).trans (h.blk ..).2.symm; rw [flatMap_map, flatMap_map]; exact q.flat fun _ _ _ _ r => r.txs
    have pl : ∀ x ∈ c.txs (F.mkBlk n.chain (ks.map (·.pack))), (planOf w (c.head x).txid).isSome = true := fun x m => by
      rw [(h.blk ..).1.mem_iff, flatMap_map] at m; obtain ⟨k, mk, m⟩ := mem_flatMap.1 m
      exact f.pl k (mapM_pack u k mk) (let ⟨_, _, r⟩ := q.left mk; r.hon) x m
    have nt : (!true || vs.any w.taint.contains) = false := any_eq_false.2 fun j m z => by
      obtain ⟨k, mk, a⟩ := mapM_all u j m; obtain ⟨_, _, r⟩ := q.left mk; exact nomatch r.hon.symm.trans ((i.taint j (contains_iff_mem.1 z)).2 k a)
    change PostSim (addBlock E w tip (F.mkBlk n.chain _) ..) (addBlock _ _ tip (F'.mkBlk n'.chain _) ..)
    generalize F.mkBlk n.chain (ks.map _) = b at *; generalize F'.mkBlk n'.chain (ks'.map _) = b' at *
    rw [addBlock_eq] at tn ⊢; rw [addBlock_eq]
    generalize hy : btry E w _ _ _ _ _ _ = y at tn; generalize hy' : btry (reE E l) _ _ _ _ _ _ _ = y'
    rcases y with _ | y <;> rcases y' with _ | y'
    · exact t.sim.emit (by rw [e, e']; exact congrArg (Ev.block _ _ · _ _ _ _) ne)
    · exact nofun
    · exact nofun
    obtain ⟨_, st, _, _, tb, a1, a2, rfl⟩ := extend_inv hy; obtain ⟨_, st', _, _, tb', b1, b2, rfl⟩ := extend_inv hy'
    cases e.symm.trans a1; cases e'.symm.trans b1; cases h.apply.1 a2; cases h.apply.2 b2
    have nd := tn _ (mem_append_right _ (.head _))
    dsimp only [Option.map_some, Option.getD_some]
    rw [bxs_mk i e, bxs_mk i' e']
    generalize (bw E w _).names = ns; generalize (bw (reE E l) _ _).names = ns'
    let g (x : c.Tx) : IForm := ⟨planOf w (c.head x).txid, verOf w x, c.tagOf n.chain b x, (c.head x).fee, (c.head x).pub, [], [], [], (c.head x).ext, 0⟩
    have zz : ∀ {α β} (f : α → β) (s : List α), (s.map f).zip s = s.map fun x => (f x, x) := fun f s => by induction s <;> simp [*]
    unfold bfin; rw [zz, zz, map_map, map_map, map_map, map_map, map_congr_left (l := c.txs b) (g := g) fun x m => by
        show bform E { w with names := ns } n.chain b (mkX w n b tb x, x) = _
        simp only [bform, show (planOf { w with names := ns } (mkX w n b tb x).head.txid).isSome = true from pl x m]; rfl,
      map_congr_left (l := c.txs b') (g := g) fun x m => by
        show bform (reE E l) (put w { X with names := ns' }) n'.chain b' (mkX _ _ b' tb' x, x) = _
        simp only [bform, put_planOf, show (planOf w (mkX (put w X) n' b' tb' x).head.txid).isSome = true from pl x (tp.symm.subset m),
          show verOf (put w { X with names := ns' }) x = verOf w x from t.verOf x, h.tag n.chain n'.chain b b']; rfl,
      nt, show (!true || vs.any (put w X).taint.contains) = false from nt, bpos_no fun _ => rfl, bpos_no fun _ => rfl,
      sort_forms tp g fun x mx y my a => ?_, t.nlen]
    · refine SimPut.emit ?_ (by simp only [epochAt, mkN, length_cons, nr.len]) nofun
      refine .of rfl (t.nodes.snoc ⟨?_, ?_, ?_⟩) t.packs (t.inbox.append ?_) t.view
      · simp only [mkN, t.nlen, nr.path]
      · exact F2.cons tp nr.cr
      · simp only [mkN, map_append, map_map]; exact nr.ids.append (tp.map _)
      · simp only [bmail, flatMap_map, put_madeBy, t.nlen]; exact tp.flatMap_right _
    · simp only [mkN, map_append, map_map] at nd
      exact pw_inj (f := fun x => (c.head x).txid) (pairwise_map.1 (pairwise_append.1 nd).2.1) mx my (plan_inj (pl x mx) a)
end DevicePrivacy.LedgerRules.Criterion.TwoOrders
