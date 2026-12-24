import LedgerRules.MoveUnderOrders
/-! One move under the two orders: send, offer, answer, prove, agg. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders.BlindTight
open List
variable {W : Type} [DecidableEq W] {c : Core W} {F F' : Alt c} {B : ParOrders c} {w : World (alt c F)} {E : Env W} {l : W → W → Bool}
  {kf : Tab (alt c F')} {pk : List (Option (PackRec (alt c F')))} {dk : List (Nat × c.Disk × Tab (alt c F'))} {G : Ghost (alt c F)} {G' : Ghost (alt c F')}
theorem PI.send {packs : List (Option (PackRec (alt c F)))} {ta se v} (h : PI B packs ta se) (a : v < packs.length)
    (g : ∀ k, packs[v]? = some (some k) → B.CP k.pack) : PI B packs ta (v :: se) :=
  ⟨forall_mem_cons.2 ⟨a, h.1⟩, h.2.1, fun j k e => ⟨fun m => by
    rcases m with m | m; exact (h.2.2 j k e).1 (.inl m)
    rcases mem_cons.1 m with rfl | m; exact g k e; exact (h.2.2 j k e).1 (.inr m), (h.2.2 j k e).2⟩⟩
theorem run2 (law : PostLaw (alt c F)) (law' : PostLaw (alt c F')) {k held} {X : Loose (alt c F')} : ∀ (st) {t t'}, (∀ f x, Step.own f x ∈ st → F'.R f x = F.R f x) → Valid t → Valid t' → FEq t t' →
    OR (fun a b => FEq a b ∧ Valid a ∧ Valid b) (runSteps E w (some k) held t st) (runSteps (reE E l) (put w X) (some k) held t' st)
  | [], _, _, _, v, v', e => .some ⟨e, v, v'⟩
  | s :: r, t, t', hR, v, v', e => by
    have q : stepF (reE E l) (put w X) (some k) held (fcts t') s = stepF E w (some k) held (fcts t) s := by
      cases s with
      | own f x =>
        show ite ((can E k (c.docWit x) && can E k (c.docFact f) && (F'.R f x).any _) = true) _ _ = ite ((can E k (c.docWit x) && can E k (c.docFact f) && (F.R f x).any _) = true) _ _
        cases a : can E k (c.docWit x) with
        | false => rfl
        | true => cases b : can E k (c.docFact f) with
          | false => rfl
          | true => rw [hR f x (.head _)]; rfl
      | via op ps =>
        have : (fcts t').contains = (fcts t).contains := funext fun f => Bool.eq_iff_iff.2 (by simp only [contains_iff_mem]; exact (e f).symm)
        simp only [stepF, this]; rfl
    rcases run_cons (E := E) (w := w) (Kn := some k) (held := held) law v s r with ⟨a, b⟩ | ⟨f, x, a, u, b⟩ <;>
      rcases run_cons (E := reE E l) (w := put w X) (Kn := some k) (held := held) law' v' s r with ⟨a', b'⟩ | ⟨f', x', a', u', b'⟩ <;>
      rw [b, b'] <;> cases a.symm.trans (q.symm.trans a')
    · exact .none
    · exact run2 law law' r (fun f x m => hR f x (.tail _ m)) u u' fun g => by simp only [fcts, map_cons, mem_cons]; exact or_congr .rfl (e g)
theorem tabs_clm {c : Core W} {w : World c} {G} (i : Inv E w G) {ks : List (PackRec c)} (m : ∀ k ∈ ks, some k ∈ w.packs) :
    fcts (ks.flatMap (·.tab)) = clm (ks.map (·.pack)) ∧ Valid (ks.flatMap (·.tab)) := by
  refine ⟨?_, valid_of i (packs_wits m)⟩
  simp only [fcts, clm, map_flatMap, flatMap_map]; simp only [flatMap_def]; rw [map_congr_left fun k u => (i.pack k (m k u)).cov.1]
theorem can_perm (m : Mono E) {a b : List W} (p : a ~ b) {d d' : Doc W} (q : d.words ~ d'.words) : can E b d' = can E a d :=
  Bool.eq_iff_iff.2 ⟨can_mono m p.symm.subset q.subset, can_mono m p.subset q.symm.subset⟩
/-- honest steps that enter the same statements -/
theorem ind2 (law : PostLaw (alt c F) ∧ PostLaw (alt c F')) {E' u u' Kn Kn' held held' g g' st st'} {t : Tab (alt c F)} {t' : Tab (alt c F')}
    (v : Valid t) (v' : Valid t') (a : ∀ s ∈ st, ∀ fs, fcts t ⊆ fs → stepF E u Kn held fs s = g s)
    (a' : ∀ s ∈ st', ∀ fs, fcts t' ⊆ fs → stepF E' u' Kn' held' fs s = g' s) (e : ∀ y, y ∈ st.map g ↔ y ∈ st'.map g') :
    OR (fun x (y : Tab (alt c F')) => ∀ f, (f ∈ fcts t ↔ f ∈ fcts t') → (f ∈ fcts x ↔ f ∈ fcts y))
      (runSteps E u Kn held t st) (runSteps E' u' Kn' held' t' st') := by
  simp only [mem_map] at e
  rcases run_ind law.1 g v a with ⟨p, q⟩ | ⟨x, p, _, q, r⟩ <;> rcases run_ind law.2 g' v' a' with ⟨p', q'⟩ | ⟨y, p', _, q', r'⟩ <;> rw [p, p']
  · exact .none
  · obtain ⟨s, m, z⟩ := (e _).1 q; exact absurd z (q' s m)
  · obtain ⟨s, m, z⟩ := (e _).2 q'; exact absurd z (q s m)
  · exact .some fun f z => by rw [r, r', z, e]
variable (h : Blind F F' E B) (t : Tight B w (tl w kf pk dk)) (i : Inv E w G) (i' : Inv (reE E l) (put w (tl w kf pk dk)) G')
include h
theorem clm_perm {ks ks'} (r : F2 (KR (F := F) (F' := F') B) ks ks') : clm (ks.map (·.pack)) ~ clm (ks'.map (·.pack)) := by
  simp only [clm, flatMap_map]; exact r.flat fun _ _ _ _ a => (h.pr a.pr).1
theorem held_nil {A : Alt c} (ks : List (PackRec (alt c A))) (p) : (ks.flatMap fun k => (c.claims k.pack).2.filter p) = [] :=
  flatMap_eq_nil_iff.2 fun k _ => by rw [(h.claims _).1]; rfl
theorem find_rel {k k' ks ks'} (p : B.PR k k') (q : F2 (KR (F := F) (F' := F') B) ks ks') :
    (ks'.find? fun x => c.docPack x.pack == c.docPack k').map (·.rel) = (ks.find? fun x => c.docPack x.pack == c.docPack k).map (·.rel) := by
  induction q with
  | nil => rfl
  | @cons y _ _ _ r _ ih =>
    rw [find?_cons, find?_cons, h.cancel r.pr p]
    cases c.docPack y.pack == c.docPack k; exact ih; exact congrArg some r.rel
include t i i'
theorem hostile (st) (cs : CS B st) : OR (fun a b => FEq a b ∧ Valid a ∧ Valid b) (runSteps E w (some w.K) w.KS w.KF st)
    (runSteps (reE E l) (put w (tl w kf pk dk)) (some w.K) w.KS kf st) :=
  run2 h.law.1 h.law.2 st (fun f x m => h.R f x (cs f x m)) (valid_of i fun _ m => mem_wits.2 (.inl m))
    (valid_of i' fun _ m => mem_wits.2 (.inl m)) t.KF
theorem hostile' (st fs) (cs : CS B st) : OR FEq ((runSteps E w (some w.K) w.KS w.KF st).bind (restrict · fs))
    ((runSteps (reE E l) (put w (tl w kf pk dk)) (some w.K) w.KS kf st).bind (restrict · fs)) :=
  (hostile h t i i' st cs).bind fun _ _ _ _ r => (restrictAlt (fun _ => .rfl) fun f _ => r.1 f).imp fun _ _ _ _ q f => by rw [q.1, q.2]
theorem s_answer (a d tip st fs) (cs : CS B st) : Goal B E l w (tl w kf pk dk) (.answer a d tip st fs) := OR.same fun s _ => OR.guard .rfl fun _ =>
  OR.same fun ⟨p, _⟩ _ => OR.img (t.node tip) fun n _ => (hostile' h t i i' st fs cs).bind fun _ _ _ _ r =>
    .some (Sim.emit (t.sim.save _ _ _ (DR.app (fun f _ => r f) (t.disk p d))) _ _)
theorem s_offer (k st) (cs : CS B st) (q : B.CP k) (T : B.T) : Goal B E l w (tl w kf pk dk) (.offer k st) := OR.guard .rfl fun g => (hostile' h t i i' st _ cs).bind fun a b _ _ r => by
  refine .some (Sim.emit' ?_ (by simp only [put_planOf, t.verOf, t.plen]) rfl)
  rw [t.plen]
  exact .of rfl (r.app t.KF) (t.packs.snoc (.some ⟨h.refl k q, rfl, rfl, rfl, fun _ => rfl⟩)) t.disks (fun _ => T) t.qN
    (t.pi.snoc (b := true) fun _ e => by cases e; exact q)
theorem s_send (v to) : Goal B E l w (tl w kf pk dk) (.send v to) := by
  show OR _ (ite (v ≥ w.packs.length) _ _) (ite (v ≥ (put w (tl w kf pk dk)).packs.length) _ _)
  rw [t.plen]; split; exact .none
  have lt : v < w.packs.length := by omega
  have r := t.pack v
  refine .some ?_
  generalize e : World.pack? (c := alt c F) _ v = a; generalize e' : World.pack? (c := alt c F') _ v = b
  replace e : w.pack? v = a := e; replace e' : (put w (tl w kf pk dk)).pack? v = b := e'
  rw [e, e'] at r
  rw [show sees (reE E l) to = sees E to from rfl]; unfold shown; rw [show sees (reE E l) to = sees E to from rfl]
  cases sees E to with
  | false => cases r <;> exact t.sim.emit _ _
  | true => cases r with
    | none => exact Sim.emit (by exact .of rfl t.KF t.packs t.disks t.qK t.qN (t.pi.send lt fun k q => nomatch e.symm.trans (pack?_iff.2 q))) _ _
    | @some k k' r =>
      obtain ⟨p1, p2, p3, _, _, p4⟩ := h.pr r.pr
      dsimp only; rw [(h.claims k.pack).1, (h.claims k'.pack).1, r.oks, r.rel]
      erw [put_owed (w := { w with sent := [v] ++ w.sent }) (X := tl w kf pk dk)]
      refine post_emit (X := { tl w kf pk dk with KF := _, KC := _ }) rfl (nr_re _) (.cons (.refl _) (.cons ?_ (.cons (.refl _) (.cons p3
        (.cons (.bag ((p2.flatMap_right _).map _)) (.refl _)))))) fun q => ?_
      · rw [show coinsOk (c := alt c F') k.oks (c.packTxs k'.pack) = coinsOk (c := alt c F) k.oks (c.packTxs k.pack) from p2.symm.all_eq]; exact .refl _
      · have q : B.CP k.pack := q _ _ _ _ _ rfl
        rw [p4 q]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, FEq.app (fun f => ?_) t.KF, t.packs, t.disks, t.qK, t.qN,
          t.pi.send lt fun y z => by cases e.symm.trans (pack?_iff.2 z); exact q⟩
        rw [show fcts k.tab = _ from (i.pack _ (pack?_mem e)).cov.1, show fcts k'.tab = _ from (i'.pack _ (pack?_mem e')).cov.1]; exact p1.mem_iff
theorem s_prove (r d tip fee dp help) : Goal B E l w (tl w kf pk dk) (.prove r d tip fee dp help) := OR.img (t.node tip) fun n e =>
    OR.same fun an _ => OR.img (t.node an) fun na _ => OR.guard .rfl fun _ => by
  refine .some ?_
  generalize ha : (Option.filter _ (w.plan? r) >>= _ : Option (World (alt c F) × PackRec (alt c F))) = a
  generalize hb : (Option.filter _ ((put w _).plan? r) >>= _ : Option (World (alt c F') × PackRec (alt c F'))) = b
  have : OR (fun x y => Sim B x.1 y.1 ∧ x.1.packs = w.packs ∧ y.1.packs = pk ∧ KR B x.2 y.2 ∧ x.2.hon = true) a b := by
    subst ha hb
    refine OR.img (put_filter (w := w) (X := tl w kf pk dk) r (·.txid.isSome)) fun x _ => ?_
    refine (t.packs? help).bind fun hs hs' u u' q => ?_
    have k := t.disk x.p d
    have s := h.prove (t.chain e) (keys c E x.p) (diskOf w x.p d).1 (diskOf (put w (tl w kf pk dk)) x.p d).1 x.plan x.sigs
      (hs.map (·.pack)) (hs'.map (·.pack)) fee dp (E.coin w.t)
    refine s.bind fun ⟨y, st, _⟩ ⟨y', st', _⟩ _ _ ⟨p1, p2, p3⟩ => ?_
    cases p1
    obtain ⟨c1, v1⟩ := tabs_clm i (mapM_pack u); obtain ⟨c2, v2⟩ := tabs_clm i' (mapM_pack u')
    dsimp only; erw [held_nil h hs, held_nil h hs']
    refine (ind2 h.law (g := stepF E w none (x.sigs ++ []) []) (g' := stepF (reE E l) (put w (tl w kf pk dk)) none (x.sigs ++ []) [])
      ((valid_of i diskOf_wits).app v1) ((valid_of i' diskOf_wits).app v2) (fun s m _ _ => ?_) (fun s m _ _ => ?_)
      (fun _ => Eq.to_iff (congrArg _ (p3.map_eq fun _ _ _ _ ⟨f, x, x', a, b, z⟩ => by subst a b; simp only [stepF]; erw [z]; rfl).symm))).bind fun tb tb' _ _ z => ?_
    · obtain ⟨_, _, _, _, _, rfl, _⟩ := p3.left m; rfl
    · obtain ⟨_, _, _, _, _, _, rfl, _⟩ := p3.flip.left m; rfl
    have z : DR B tb tb' := fun f a => z f ((k.app fun f _ => by rw [c1, c2]; exact (clm_perm h q).mem_iff) f a)
    refine (restrictAlt (fun _ => .rfl) fun f m => z f ((h.claims _).2 f m)).bind fun _ _ _ _ _ => .some ⟨(t.sim.name _ _ _).save _ _ _ z, rfl, rfl,
      ⟨p2, rfl, congrArg (approval x ++ filter _ ·) ?_, rfl, fun _ => rfl⟩, rfl⟩
    simp only [flatMap_def]; rw [q.map_eq fun _ _ _ _ a => a.oks]
  rw [t.plen]
  cases this with
  | none => exact Sim.emit (by exact .of rfl t.KF (t.packs.snoc .none) t.disks t.qK t.qN (t.pi.snoc (b := false) nofun)) _ _
  | @some x y z =>
    obtain ⟨x, k⟩ := x; obtain ⟨y, k'⟩ := y; obtain ⟨⟨X, rfl, u⟩, p1, p2, p3, p4⟩ := z
    refine Sim.emit ?_ _ _
    exact ⟨{ X with packs := _ }, rfl, { u with packs := t.packs.snoc (.some p3), pi := p1 ▸ u.pi.snoc (b := false) fun _ e => by cases e; exact p4 }⟩
omit h i i' in
theorem mixed {vs : List Nat} {ks} (g : mixOk w vs = true) (u : vs.mapM w.pack? = some ks) :
    if vs.any w.taint.contains then Ps B (ks.map (PackRec.pack (c := alt c F))) else ks.all (·.hon) = true := by
  unfold mixOk at g; split
  · next a =>
    rw [a] at g; refine forall_mem_map.2 fun k m => ?_
    obtain ⟨j, mj, e⟩ := mapM_mem u k m
    exact (t.pi.2.2 j k (pack?_iff.1 e)).1 (by simpa using all_eq_true.1 g j mj)
  · next a =>
    refine all_eq_true.2 fun k m => ?_
    obtain ⟨j, mj, e⟩ := mapM_mem u k m
    exact (t.pi.2.2 j k (pack?_iff.1 e)).2 fun q => a (any_eq_true.2 ⟨j, mj, contains_iff_mem.2 q⟩)
theorem s_agg (a tip op args) : Goal B E l w (tl w kf pk dk) (.agg a tip op args) := OR.img (t.node tip) fun n e => OR.guard .rfl fun mx => by
  have T : args.any w.taint.contains = true → B.T := fun a => t.qK fun z => by rw [z] at a; simp at a
  refine .some ?_
  generalize ha : (mapM (m := Option) _ args >>= _ : Option (PackRec (alt c F))) = x
  generalize hb : (mapM (m := Option) _ args >>= _ : Option (PackRec (alt c F'))) = y
  have : OR (fun k k' => KR B k k' ∧ if args.any w.taint.contains then B.CP k.pack else k.hon = true) x y := by
    subst ha hb
    refine (t.packs? args).bind fun ks ks' u u' q => ?_
    have mx := mixed t mx u
    have fin : ∀ an an' (v : World (alt c F)) (v' : World (alt c F')), OR (fun k k' => KR (F := F) (F' := F') B k k' ∧ if args.any w.taint.contains then B.CP k.pack else k.hon = true)
      (do let pub := pruned (alt c F) n ++ ks.flatMap (fun k => (c.docPack k.pack).words) ++
            (List.range (16 + (ks.map fun k => (c.docPack k.pack).size).sum)).map (E.coin w.t)
          let (k, st) ← F.agg n.chain op (ks.map (·.pack)) (E.coin w.t)
          guard (can E pub (c.docPack k))
          let cl ← (runSteps E v (some pub) [] (ks.flatMap (·.tab)) st).bind (restrict (c := alt c F) · (c.claims k).1)
          pure ⟨k, cl, none, tip, an, ks.all (·.hon), ks.flatMap (fun x => x.anchor :: x.was), oksIn (c := alt c F) k ((if op == .merge then ks else ks.take 1).flatMap (·.oks)), ((ks.find? fun x => c.docPack x.pack == c.docPack k).map (·.rel)).getD w.t⟩)
      (do let pub := pruned (alt c F) n ++ ks'.flatMap (fun k => (c.docPack k.pack).words) ++
            (List.range (16 + (ks'.map fun k => (c.docPack k.pack).size).sum)).map (E.coin w.t)
          let (k, st) ← F'.agg n.chain op (ks'.map (·.pack)) (E.coin w.t)
          guard (can E pub (c.docPack k))
          let cl ← (runSteps (reE E l) v' (some pub) [] (ks'.flatMap (·.tab)) st).bind (restrict (c := alt c F') · (c.claims k).1)
          pure ⟨k, cl, none, tip, an', ks'.all (·.hon), ks'.flatMap (fun x => x.anchor :: x.was), oksIn (c := alt c F') k ((if op == .merge then ks' else ks'.take 1).flatMap (·.oks)), ((ks'.find? fun x => c.docPack x.pack == c.docPack k).map (·.rel)).getD w.t⟩) := by
      intro an an' v v'
      rw [q.map_eq (f := fun k => (c.docPack k.pack).size) (g := fun k => (c.docPack k.pack).size) fun _ _ _ _ a => (h.pr a.pr).2.2.2.2.1]
      refine (h.agg (t.chain e) op _ (q.map fun _ _ _ _ a => a.pr)).bind fun ⟨k, st⟩ ⟨k', st'⟩ _ _ ⟨p1, p2, p3, p4⟩ => ?_
      have pp := ((q.flat (f := fun k => (c.docPack k.pack).words) (g := fun k => (c.docPack k.pack).words) fun _ _ _ _ a => (h.pr a.pr).2.2.2.1).append_left
        (pruned (alt c F) n)).append_right ((List.range (16 + (ks.map fun k => (c.docPack k.pack).size).sum)).map (E.coin w.t))
      generalize _ ++ map (E.coin w.t) _ = pub at pp; generalize _ ++ map (E.coin w.t) _ = pub' at pp
      have cn : can E pub' = can E pub := funext fun d => can_perm h.mono pp (.refl _)
      obtain ⟨c1, v1⟩ := tabs_clm i (mapM_pack u); obtain ⟨c2, v2⟩ := tabs_clm i' (mapM_pack u')
      have cp := clm_perm h q
      refine OR.guard (by rw [can_perm h.mono pp (h.pr p1).2.2.2.1]) fun _ => OR.bind (R := fun _ _ => True) ?_ fun _ _ _ _ _ => .some ⟨⟨p1, rfl, ?_, ?_, nofun⟩, ?_⟩
      · have all : ∀ {ps fs : List c.Fact}, ps ⊆ fs → ps.all fs.contains = true := fun s => all_eq_true.2 fun _ m => contains_iff_mem.2 (s m)
        refine (ind2 h.law (g := stepF E v (some pub) [] (clm (ks.map (·.pack)))) (g' := stepF (c := alt c F) E v (some pub) [] (clm (ks.map (·.pack)))) v1 v2
          (fun s m fs z => ?_) (fun s m fs z => ?_) fun _ => (p2.map _).mem_iff).bind fun _ _ _ _ z =>
          (restrictAlt (fun _ => (h.pr p1).1.mem_iff) fun f _ => z f (by rw [c1, c2]; exact cp.mem_iff)).imp fun _ _ _ _ _ => trivial
        · obtain ⟨o, ps, rfl, y⟩ := p3 s m
          simp only [stepF]; erw [all y, all (y.trans (c1 ▸ z))]
        · obtain ⟨o, ps, rfl, y⟩ := p3 s (p2.symm.subset m)
          simp only [stepF, Option.all_some]; erw [all y, all ((y.trans cp.subset).trans (c2 ▸ z)), cn]
      · simp only [oksIn, flatMap_def, apply_ite (map _), map_take]; rw [q.map_eq fun _ _ _ _ a => a.oks]
        exact filter_congr fun _ _ => (h.pr p1).2.1.symm.any_eq
      · exact congrArg (Option.getD · w.t) (find_rel h p1 q)
      · split at mx
        · rw [if_pos ‹_›]; exact p4 (T ‹_›) mx
        · rw [if_neg ‹_›]; exact mx
    cases op with
    | lift d => exact OR.same fun an _ => fin _ _ _ _
    | merge => exact OR.bind (R := fun _ _ => True) (by cases q; exact .none; exact .some trivial) fun _ _ _ _ _ => fin _ _ _ _
    | cut => exact OR.bind (R := fun _ _ => True) (by cases q; exact .none; exact .some trivial) fun _ _ _ _ _ => fin _ _ _ _
  refine Sim.emit' ?_ (by rw [this.isSome]; exact congrArg (Ev.agg · _ _ _ _ _) t.plen) rfl
  rw [t.plen]
  exact .of rfl t.KF (t.packs.snoc (this.imp fun _ _ _ _ r => r.1)) t.disks (fun z => by
    cases y : args.any w.taint.contains; exact t.qK (by simpa [y] using z); exact T y) t.qN (t.pi.snoc fun k q => let ⟨_, _, r⟩ := this.left q; r.2)
end LedgerRules.Criterion.TwoOrders.BlindTight
