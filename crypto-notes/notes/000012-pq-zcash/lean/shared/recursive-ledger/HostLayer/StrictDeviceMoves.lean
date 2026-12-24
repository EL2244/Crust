import HostLayer.StrictDeviceWorld
/-! One move is one move of the first core. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.StrictDevice
open List LedgerRules.Criterion LedgerRules.Criterion.TwoOrders
variable {W : Type} [DecidableEq W] {c : Core W} {Y : Swap c} {w : World Y.core} {X : List (Doc W)} {E : Env W}
  {Gd : World c → Prop}
theorem po {k u' e e' d d'} {u : World Y.core} (a : u' = put u X := by rfl) (b : e' = e := by rfl) (g : d'.words = d.words := by rfl)
    (z : u.view = k := by rfl) : Po k X (World.emit u e d) (World.emit u' e' d') := ⟨d, d', by rw [a, b]; unfold World.emit; rw [g]; rfl, by rw [← z]; rfl⟩
theorem w_join (L : Y.Law E Gd) (h : Ok Gd w) (r hon hos od) : Goal E w X (.join r hon hos od) := OR.guard (by rw [put_len.1]; rfl) fun g => by
  have a : (fun i => ((put w X).plan? i).map (·.part)) = fun i => (w.plan? i).map (·.part) := funext fun i => by
    rw [put_plan]; cases w.plan? i <;> rfl
  refine .some ?_
  rw [a, put_plan]
  generalize hy : (w.plan? r >>= _ : Option (PlanRec Y.core)) = y
  generalize hz : ((w.plan? r).map reP >>= _ : Option (PlanRec c)) = z
  obtain rfl : z = y.map reP := by
    subst hy hz
    cases ex : w.plan? r with
    | none => rfl
    | some x =>
      show (_ >>= _) = Option.map _ (_ >>= _)
      cases hon.mapM fun i => (w.plan? i).map (·.part) with
      | none => rfl
      | some ps =>
        show (c.join x.plan (ps ++ hos) (if od.isEmpty then range (acts w (r :: hon)) else od) >>= _) =
          Option.map _ (c.join x.plan (ps ++ hos) (if od.isEmpty then range (acts w (r :: hon)) else od) >>= _)
        cases ej : c.join x.plan (ps ++ hos) (if od.isEmpty then range (acts w (r :: hon)) else od); rfl
        obtain ⟨_, h⟩ := h
        have := (L.sg (E.seed x.p) _).trans (congrArg _ (L.join (r := r) (x := reP x) h (by rw [put_plan, ex]; rfl)
          (fun _ _ _ _ m => by have := all_eq_true.1 (Bool.and_eq_true_iff.1 g).2 _ m; simp at this) ej))
        show some (PlanRec.mk ..) = some (PlanRec.mk ..); erw [← this]
  clear hy hz
  rw [show (y.map reP).toList.flatMap (·.outs.zipIdx) = y.toList.flatMap (·.outs.zipIdx) by cases y <;> rfl]
  erw [put_names]
  generalize hv : foldl _ w _ = v
  rw [put_plan]
  refine po ((fun (a : World c) (b : World Y.core) (e : a = put b X) => (by rw [e, put_note, put_name] : a.name (noteAt a (.chg r 0)).toList (some r) (some (.chg r 0)) =
    put (b.name (noteAt b (.chg r 0)).toList (some r) (some (.chg r 0))) X)) _ _ ?_) (by cases y <;> rfl) rfl (hv ▸ fold_V ..)
  rw [show (((v.plan? r).map reP).toList.map fun x => (x.tip, x.req)) = (v.plan? r).toList.map fun x => (x.tip, x.req) by cases v.plan? r <;> rfl,
    show (y.map reP).isNone = y.isNone by cases y <;> rfl]
  simp only [put, map_set]
theorem w_plan (p d tip q tape) : Goal E w X (.plan p d tip q tape) := OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
  rw [show payee E (put w X) = payee E w from funext fun y => by cases y <;> rfl]
  refine OR.same fun outs _ => OR.same fun chg _ => ?_
  dsimp only
  generalize hk : List.eraseDups (w.hkeys ++ _) = hks
  erw [hk, show noteAt (put { w with hkeys := hks } X) = noteAt { w with hkeys := hks } from funext put_note, put_len.1]
  generalize hi : mapM (m := Option) _ q.ins = ins
  erw [hi]
  rcases ins with _ | ins
  · exact .some (po (by simp only [put, map_append]; rfl))
  · dsimp only
    erw [put_disk (w := { w with hkeys := hks }) (X := X)]
    generalize hz : c.part _ _ _ _ _ = z
    try erw [hz]
    cases z with
    | none => exact .some (po (by simp only [put, map_append]; rfl))
    | some x =>
      obtain ⟨pl, pt, dk⟩ := x
      refine .some ?_
      rw [show ∀ l, align (c := c) l outs = align (c := Y.core) l outs from fun _ => by krfl]
      erw [put_names (w := { w with hkeys := hks }) (X := X), put_name]
      exact po (by simp only [put, World.save, map_append]; rfl) rfl rfl (fold_V ..)
theorem w_press (L : Y.Law E Gd) (h : Ok Gd w) (r to) : Goal E w X (.press r to) := OR.ite (by rw [put_len.1]; rfl) fun _ => .some (by
  rw [put_closed]
  generalize hx : (w.plan? r).filter (·.closed) = x; rcases x with _ | x
  · exact po
  · dsimp only [Option.map_some]
    rw [show device c E x.p (c.sreq x.plan x.p) = device Y.core E x.p (c.sreq x.plan x.p) from let ⟨a, b⟩ := Option.filter_eq_some_iff.1 hx; congrArg (Option.map _) (h.shut L a b _).symm]
    generalize device Y.core E x.p (c.sreq x.plan x.p) = y; rcases y with _ | ⟨D, ss⟩
    · exact po
    · exact po (by simp only [put, map_set]; rfl))
theorem w_prove (r d tip fee dp help) : Goal E w X (.prove r d tip fee dp help) := OR.img (put_node tip) fun n e =>
    OR.same fun an _ => OR.img (put_node an) fun na _ => OR.guard .rfl fun _ => by
  refine .some ?_
  generalize ha : (Option.filter _ (w.plan? r) >>= _ : Option (World Y.core × PackRec Y.core)) = a
  generalize hb : (Option.filter _ ((put w _).plan? r) >>= _ : Option (World c × PackRec c)) = b
  have : OR (fun x y => y = (put x.1 X, reK x.2) ∧ x.1.view = w.view) a b := by
    subst ha hb
    refine OR.img (put_filter (w := w) (X := X) r (·.txid.isSome)) fun x _ => ?_
    refine OR.img (put_packs help) fun hs _ => ?_
    dsimp only; simp only [map_map, flatMap_map, put_run', put_disk]
    refine OR.same fun ⟨k, st, dk⟩ _ => ?_
    exact OR.same fun _ _ => OR.same fun _ _ => .some ⟨by erw [put_name]; rfl, rfl⟩
  rw [put_len.2.1]
  cases this with
  | none => exact po (by simp only [put, map_append]; rfl)
  | some z => obtain ⟨rfl, z⟩ := z; exact po (by simp only [put, map_append]; rfl) rfl rfl z
theorem w_send (v to) : Goal E w X (.send v to) := by
  show OR _ (ite (v ≥ w.packs.length) _ _) (ite (v ≥ (put w X).packs.length) _ _)
  rw [put_len.2.1]; split; exact .none
  refine .some ?_
  generalize (if sees E to = true then [v] else []) = s
  erw [put_pack (w := { w with sent := s ++ w.sent }) (X := X)]
  generalize World.pack? (c := Y.core) _ v = a
  unfold shown; rcases a with _ | k
  · cases sees E to <;> exact po
  · dsimp only [Option.map_some]; erw [put_owed (w := { w with sent := s ++ w.sent }) (X := X)]
    cases sees E to <;> exact po
theorem put_extend {tip b tab held} : OR (fun z z' => z' = (reN z.1, z.2)) (extend E w tip b tab held) (extend E (put w X) tip b tab held) :=
  OR.img (put_node tip) fun n _ =>
    OR.same fun ⟨st, fs, ss⟩ _ => OR.same fun tb _ => OR.guard (by unfold extOk; dsimp only; rw [map_map]; rfl) fun _ => .some (by
      simp only [put_planOf, put_len.2.2, reN, map_append, map_map, all_map]; rfl)
theorem w_block {tip b tab held packs hon} :
    Po w.view X (addBlock E w tip b tab held packs hon) (addBlock E (put w X) tip b tab held packs hon) := by
  have fm : ∀ {β} (f : PackRec c → β), (packs.filterMap (put w X).pack?).map f = (packs.filterMap w.pack?).map (f ∘ reK) := fun f => by
    rw [show (put w X).pack? = _ from funext put_pack, ← map_filterMap, map_map]
  have : OR (fun z z' => z' = (reN z.1, z.2)) (btry E w tip b tab held packs hon) (btry E (put w X) tip b tab held packs hon) := by
    unfold btry; simp only [flatMap_def]; rw [fm]
    show OR _ (ite (coinsOk (c := Y.core) ?x _ = true) _ _) (ite (coinsOk (c := Y.core) ?x _ = true) _ _)
    cases coinsOk (c := Y.core) _ _; exact .none; exact put_extend
  rw [addBlock_eq, addBlock_eq]
  generalize btry E w _ _ _ _ _ _ = z at this; generalize btry E _ _ _ _ _ _ _ = z' at this
  cases this with
  | none => exact po rfl (by rw [put_node]; cases w.nodes[tip]? <;> rfl)
  | @some z z' r =>
    subst r
    have x : bxs (put w X) (reN z.1, z.2) = (bxs w z).map reX := by simp only [bxs, put_len.2.2, filter_map]; rfl
    dsimp only [Option.map_some, Option.getD_some]; rw [x]
    generalize bxs w _ = xs
    have ml : bmail E (put w X) (xs.map reX) = bmail E w xs := by simp only [bmail, flatMap_map, put_madeBy, put_len.2.2]; rfl
    have s : bw E (put w X) (xs.map reX) = put (bw E w xs) X := by
      unfold bw bchg
      rw [put_chg, ml, ← put_nameS, ← put_name]
      simp only [flatMap_map, map_flatMap, map_map]; rfl
    rw [s, show (put (bw E w xs) X).names = (bw E w xs).names.map reA from rfl]; generalize (bw E w xs).names = ns
    unfold bfin; rw [ml, put_len.2.2, map_map]
    erw [put_owed (w := { w with names := ns }) (X := X), ← map_filterMap, ← map_filterMap, fm]
    refine po (by simp only [put, map_append]; rfl) ?_ rfl
    rw [zip_map_left, map_map]
    refine congrArg (fun f => Ev.block _ _ _ _ (mergeSort (bpos _ (map f _)) fle) _ _) (funext fun y => ?_)
    show bform E (put { w with names := ns } X) _ b (reX y.1, y.2) = _
    simp only [bform, put_planOf, put_verOf, show nmS E (put _ _) = _ from funext put_nmS, put_nm] <;> rfl
theorem w_agg (a tip op args) : Goal E w X (.agg a tip op args) := OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
  refine .some ?_
  rw [put_len.2.1]
  generalize hs : (if args.any w.taint.contains = true then [w.packs.length] else []) ++ w.taint = s
  erw [hs]
  generalize ha : (mapM (m := Option) _ args >>= _ : Option (PackRec Y.core)) = y
  generalize hb : (mapM (m := Option) _ args >>= _ : Option (PackRec c)) = z
  have : OR (fun x y => y = reK x) y z := by
    subst ha hb
    refine OR.img (put_packs (w := { w with taint := s }) (X := X) args) fun ks _ => ?_
    have q := fun k t st => put_run' (w := { w with taint := s }) (X := X) (E := E) (k := k) (held := []) st t
    cases op <;> (
      simp only [map_map, flatMap_map, all_map, find?_map, head?_map, Option.map_map, ← map_take, ← apply_ite (List.map reK)]
      refine OR.same fun an _ => OR.same fun ⟨k, st⟩ _ => OR.guard .rfl fun _ => ?_
      erw [q]; exact OR.same fun _ _ => .some rfl)
  cases this with
  | none => exact po (by simp only [put, map_append]; rfl)
  | some z => subst z; exact po (by simp only [put, map_append]; rfl)
theorem step_sim (L : Y.Law E Gd) (h : Ok Gd w) (m) : Goal E w X m := by
  cases m with
  | plan => exact w_plan .. | join => exact w_join L h .. | press => exact w_press L h .. | prove => exact w_prove .. | send => exact w_send ..
  | agg => exact w_agg ..
  | nop => exact .some po
  | part r => exact OR.ite rfl fun _ => .some (by rw [put_plan]; cases w.plan? r <;> exact po)
  | pressX p s =>
    exact OR.guard (by unfold can; rw [L.ws]; rfl) fun _ => by
      rw [show device c E p (Y.sp s) = device Y.core E p s from congrArg (Option.map _) (L.sg ..).symm]
      generalize device Y.core E p s = y; rcases y with _ | ⟨D, ss⟩ <;> exact .some (po rfl rfl (congrArg (· ++ _) (L.ws s)))
  | job r tip _ _ to =>
    exact OR.img (put_node tip) fun n e => OR.same fun an _ => by
      rw [put_closed]; generalize (w.plan? r).filter (·.closed) = x
      cases x <;> cases sees E to <;> exact .some po
  | ask a i d tip pol to =>
    exact OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
      rw [put_note]; exact .some po
  | serve s d tip =>
    exact OR.same fun ⟨p, q⟩ _ => OR.img (put_node tip) fun n e => by
      dsimp only; rw [put_len.2.1, put_disk]; erw [put_run', put_run']
      exact .some (po (by simp only [put, World.save, map_append, map_cons, map_nil, Option.map_bind, Option.map_map, Function.comp_def]; rfl))
  | answer a d tip =>
    exact OR.same fun s _ => OR.guard .rfl fun _ => OR.same fun ⟨p, _⟩ _ => OR.img (put_node tip) fun n _ => by
      erw [put_run']; rw [put_disk]; exact OR.same fun _ _ => .some po
  | mine tip vs =>
    exact OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
      rw [put_packs]
      cases u : vs.mapM w.pack? with
      | none => exact .some po
      | some ks => dsimp only [Option.map_some]; simp only [map_map, flatMap_map]; exact .some w_block
  | forge tip b st => exact OR.guard .rfl fun _ => by erw [put_run']; exact OR.same fun _ _ => .some w_block
  | offer p st =>
    exact OR.guard .rfl fun _ => by
      erw [put_run']; exact OR.same fun _ _ => .some (po (by simp only [put, map_append, length_map]; rfl) (by simp only [put_planOf, put_verOf, put_len.2.1]))
  | deliver a n tip => exact OR.guard (by rw [put_len.2.2]; rfl) fun _ => by erw [put_chg, put_name]; exact .some (po rfl (by rw [put_nm] <;> rfl) rfl (by obtain ⟨_, e⟩ := chg_eq w [sv n]; rw [e]; rfl))
  | credit a i d tip =>
    exact OR.img (put_node tip) fun n e => by
      rw [put_note, put_disk, show inboxAt (put w X) a.1 (reN n) = inboxAt w a.1 n from rfl]
      generalize diskOf w a.1 d = dk; obtain ⟨dk, tab⟩ := dk
      dsimp +instances only
      generalize hy : (noteAt w i).filter _ = y; try erw [hy]
      generalize hz : Option.getD _ (false, dk) = z; try erw [hz]
      obtain ⟨b, _⟩ := z
      cases b <;> cases i <;> exact .some po
  | reveal x =>
    exact OR.ite rfl fun _ => by
      cases x with
      | note i => exact .some (by rw [put_note]; exact po)
      | plan r => refine .some ?_; rw [put_closed]; generalize (w.plan? r).filter (·.closed) = x; cases x <;> exact po
      | _ => exact .some po
theorem step_ok (L : Y.Law E Gd) (h : Ok Gd w) {m v} (e : step E w m = some v) : Ok Gd v :=
  let ⟨X, g⟩ := h; let ⟨_, s, _, _, q, _⟩ := (step_sim (X := X) L h m).left e; ⟨_, q ▸ L.step g s⟩
end LedgerRules.StrictDevice
