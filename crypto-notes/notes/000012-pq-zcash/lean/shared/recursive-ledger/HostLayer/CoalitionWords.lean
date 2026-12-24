import HostLayer.InvariantPreservation
import LedgerRules.GameWin
/-! With a private disk, stolen disks included: a coalition that writes any word gains nothing from words.
    The erased world and the one-move step, with the coalition's words left free. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.HostCore.StolenDiskClass
open List LedgerRules.Criterion LedgerRules.Criterion.TwoOrders
variable {W : Type} {c : Core W} {Y : Cached c}
@[reducible] def allE (E : Env W) : Env W := { E with knows := fun _ _ => true }
def put (w : World Y.core) (X : List W × List (Doc W)) : World c :=
  { t := w.t, nodes := w.nodes.map reN, log := w.log, presses := w.presses, K := X.1, KF := w.KF, KS := w.KS, view := X.2, ev := w.ev,
    plans := w.plans.map (·.map reP), packs := w.packs.map (·.map reK), asks := w.asks, heard := w.heard, hkeys := w.hkeys, KC := w.KC,
    taint := w.taint, sent := w.sent, got := w.got, disks := w.disks.map fun y => (y.1, c.disk0, y.2.2), inbox := w.inbox, credits := w.credits, names := w.names.map reA,
    bad := w.bad, paks := w.paks, refused := w.refused }
variable [DecidableEq W] {w : World Y.core} {X : List W × List (Doc W)} {E0 : Env W}
local notation "E" => allE E0
theorem put_plan (r) : (put w X).plan? r = (w.plan? r).map reP := by
  simp only [World.plan?, put, getElem?_map]; rcases w.plans[r]? with _ | _ | _ <;> rfl
theorem put_note (i) : noteAt (put w X) i = noteAt w i := by
  cases i <;> simp only [noteAt, put_plan]
  · cases w.plan? _ <;> rfl
  · cases w.plan? _ <;> rfl
  · rfl
theorem put_planOf (i) : planOf (put w X) i = planOf w i := by
  simp only [planOf, put, findIdx?_map]; congr 1; funext x; cases x <;> rfl
theorem put_planL : (put w X).planL = w.planL.map (Prod.map reP id) := by
  simp only [World.planL, put, zipIdx_map, filterMap_map, map_filterMap]; congr 1; funext ⟨x, _⟩; cases x <;> rfl
theorem put_plansOf (i) : plansOf (put w X) i = (plansOf w i).map (Prod.map reP id) := by
  simp only [plansOf, put_planL, filter_map]; rfl
theorem put_madeBy (h) : madeBy (put w X) h = madeBy w h := by simp only [madeBy, put_plansOf, flatMap_map]; rfl
theorem put_owed (ts) : owed E (put w X) ts = owed E w ts := by simp only [owed, put_madeBy]; rfl
theorem put_nmS (s) : nmS E (put w X) s = nmS E w s := by
  have a : ∀ i : Nat, ((put w X).names[i]?).bind (·.note) = (w.names[i]?).bind (·.note) ∧ ((put w X).names[i]?).bind (·.src) = (w.names[i]?).bind (·.src) ∧
      ((put w X).names[i]?).bind (·.ref) = (w.names[i]?).bind (·.ref) := fun i => by
    simp only [put, getElem?_map]; cases w.names[i]? <;> exact ⟨rfl, rfl, rfl⟩
  have b : ∀ p : Name c → Bool, (put w X).names.findIdx p = w.names.findIdx (p ∘ reA) := fun p => by simp only [put, findIdx_map]
  have b' : ∀ p : Name c → Bool, (put w X).names.findIdx? p = w.names.findIdx? (p ∘ reA) := fun p => by simp only [put, findIdx?_map]
  simp only [nmS, a, b, b']; krfl
theorem names_re (xs : List (Name Y.core)) {w' : World c} (h : w'.names = w.names.map reA) :
    (w'.nameS (xs.map reA)).names = (w.nameS xs).names.map reA := by
  simp only [World.nameS, h]
  generalize w.names = s
  induction xs generalizing s with
  | nil => rfl
  | cons x r ih =>
    rw [map_cons, foldl_cons, foldl_cons, ← ih]; congr 1
    rw [any_map]; show ite (s.any (·.nid == x.nid) = true) _ _ = _
    split
    · rw [map_map, map_map]; congr 1; funext y; show ite ((y.nid == x.nid) = true) _ _ = reA (ite _ _ _); split <;> rfl
    · rw [map_append]; rfl

theorem put_nm : nm E (put w X) = nm E w := funext fun _ => put_nmS _
theorem put_filter (r) (p : PlanRec c → Bool) : ((put w X).plan? r).filter p = ((w.plan? r).filter (p ∘ reP)).map reP := by
  rw [put_plan]; cases w.plan? r with | none => rfl | some x => simp only [Option.map_some, Option.filter_some, Function.comp]; split <;> rfl
theorem put_closed (r) : ((put w X).plan? r).filter (·.closed) = ((w.plan? r).filter (·.closed)).map reP := put_filter ..
theorem put_len : (put w X).plans.length = w.plans.length ∧ (put w X).packs.length = w.packs.length ∧ (put w X).nodes.length = w.nodes.length :=
  ⟨length_map _, length_map _, length_map _⟩
theorem put_node (i : Nat) : (put w X).nodes[i]? = (w.nodes[i]?).map reN := getElem?_map
theorem put_pack (v) : (put w X).pack? v = (w.pack? v).map reK := by
  simp only [World.pack?, put, getElem?_map]; rcases w.packs[v]? with _ | _ | _ <;> rfl
theorem put_packs : ∀ vs : List Nat, vs.mapM (put w X).pack? = (vs.mapM w.pack?).map (·.map reK)
  | [] => rfl
  | v :: r => by rw [mapM_cons, mapM_cons, put_pack, put_packs r]; cases w.pack? v; rfl; cases r.mapM w.pack? <;> rfl
theorem put_verOf (x) : verOf (put w X) x = verOf w x := by
  have : (put w X).packL = w.packL.map (Prod.map reK id) := by
    simp only [World.packL, put, zipIdx_map, filterMap_map, map_filterMap]; congr 1; funext ⟨x, _⟩; cases x <;> rfl
  simp only [verOf, this, find?_map, Option.map_map]; rfl
theorem put_nameS (xs) : (put w X).nameS (xs.map reA) = put (w.nameS xs) X :=
  congrArg (fun s => { put w X with names := s }) (names_re (w' := put w X) xs rfl)
theorem put_name (ns a b) : (put w X).name ns a b = put (w.name ns a b) X := by
  have := put_nameS (w := w) (X := X) (ns.map fun n => ⟨c.nid n, some n, a, b⟩); rw [map_map] at this; exact this
theorem put_fold {α β} (r : α → β) {f g} (k : ∀ u x, g (put u X) (r x) = put (f u x) X) : ∀ (a : List α) (w : World Y.core),
    (a.map r).foldl g (put w X) = put (a.foldl f w) X
  | [], _ => rfl | x :: a, w => by rw [map_cons, foldl_cons, k, put_fold r k a]; rfl
theorem put_chg (ss) : (put w X).nameChg ss = put (w.nameChg ss) X := by
  unfold World.nameChg; rw [put_len.1]
  conv => lhs; rw [← map_id (range _)]
  refine put_fold id (fun u r => ?_) _ w
  conv => lhs; rw [← map_id ss]
  exact put_fold id (fun u s => by simp only [put_note]; exact put_name ..) ss u
theorem put_names {α} (f : α → List c.Note) (g : α → Option Nat) (k : α → Option NRef) (a : List α) : a.foldl (fun u x => u.name (f x) (g x) (k x)) (put w X) =
    put (a.foldl (fun u x => u.name (f x) (g x) (k x)) w) X := by
  have := put_fold (Y := Y) (X := X) id (g := fun u x => u.name (f x) (g x) (k x)) (fun _ _ => put_name ..) a w; rwa [map_id] at this
theorem fold_V {α} (f : α → List c.Note) (g : α → Option Nat) (k : α → Option NRef) (a : List α) (w : World Y.core) :
    (a.foldl (fun u x => u.name (f x) (g x) (k x)) w).view = w.view := by obtain ⟨_, e⟩ := fold_name (c := Y.core) f g k a w; rw [e]
theorem put_run {k k' held} (e : k'.map (can E) = k.map (can E)) : ∀ st t, runSteps E (put w X) k' held t st = runSteps E w k held t st := by
  have q : ∀ f : (Doc W → Bool) → Bool, (k'.all fun a => f (can E a)) = k.all fun a => f (can E a) := fun f => by
    have := congrArg (Option.all f) e; rwa [Option.all_map, Option.all_map] at this
  intro st; induction st with
  | nil => intro; rfl
  | cons s r ih => intro t; cases s with
    | own f x => rw [runSteps, runSteps, q fun a => a (c.docWit x) && a (c.docFact f)]; simp only [ih]; rfl
    | via op ps => rw [runSteps, runSteps, q fun a => a (c.docOp op) && ps.all fun f => a (c.docFact f)]; simp only [ih]; krfl
theorem fair_put (mde) : fair mde (put w X) = fair mde w := by
  have : ∀ n, seedsOn (put w X) (reN n) = seedsOn w n := fun n => by simp only [seedsOn, put_plansOf, flatMap_map]; rfl
  unfold fair fair0; simp only [show (put w X).nodes = w.nodes.map reN from rfl, all_map, Function.comp_def, this]; rfl
theorem put_disk (p d) : diskOf (put w X) p d = (c.disk0, (diskOf w p d).2) := by
  unfold diskOf; split; rfl
  simp only [put, filter_map, getElem?_map, Function.comp_def]; cases (w.disks.filter (·.1 == p))[d - 1]? <;> rfl
theorem put_save (u : ∀ a b : c.Disk, a = b) (p d d' t) : (put w X).save p d' t = put (w.save p d t) X := by
  rw [u d' c.disk0]; simp only [put, World.save, map_append]; rfl
theorem put_runK {a b held} (st t) : runSteps E (put w X) (some a) held t st = runSteps E w (some b) held t st := put_run (k := some b) (k' := some a) rfl st t
theorem put_run' {k held} (st t) : runSteps E (put w X) k held t st = runSteps E w k held t st := put_run rfl st t
variable {priv : Bool} {Inv : (Acct → c.PK) → Y.D → Prop}
def Po (th : Bool) (k : List (Doc W)) (X : List W × List (Doc W)) (v : World Y.core) (v' : World c) : Prop := ∃ d X', v' = put v X' ∧ v.view = d :: k
abbrev Goal (E0 : Env W) (w : World Y.core) (X : List W × List (Doc W)) (m : Move Y.core) : Prop :=
  OR (Po (theft m) w.view X) (step (allE E0) w m) (step (allE E0) (put w X) (reM m))
theorem po {th k u' e e' d d'} {u : World Y.core} (a : u' = put u X := by rfl) (b : e' = e := by rfl) (g : d' = d := by rfl)
    (z : u.view = k := by rfl) : Po th k X (World.emit u e d) (World.emit u' e' d') := ⟨d, (_, d' :: X.2), by rw [a, b]; rfl, by rw [← z]; rfl⟩
theorem sv' (L : Y.Law priv Inv) {u' : World c} {p d d' t} (a : u' = put w X) : u'.save p d' t = put (w.save p d t) X := a ▸ put_save L.unit ..
theorem w_join (r hon hos od) : Goal E0 w X (.join r hon hos od) := OR.guard (by rw [put_len.1]; rfl) fun _ => by
  have a : (fun i => ((put w X).plan? i).map (·.part)) = fun i => (w.plan? i).map (·.part) := funext fun i => by
    rw [put_plan]; cases w.plan? i <;> rfl
  refine .some ?_
  rw [a, put_plan]
  generalize hy : (w.plan? r >>= _ : Option (PlanRec Y.core)) = y
  generalize hz : ((w.plan? r).map reP >>= _ : Option (PlanRec c)) = z
  obtain rfl : z = y.map reP := by
    subst hy hz
    cases w.plan? r with
    | none => rfl
    | some x =>
      show (_ >>= _) = Option.map _ (_ >>= _)
      cases hon.mapM fun i => (w.plan? i).map (·.part) with
      | none => rfl
      | some ps =>
        show (c.join x.plan (ps ++ hos) (if od.isEmpty then range (acts w (r :: hon)) else od) >>= _) =
          Option.map _ (c.join x.plan (ps ++ hos) (if od.isEmpty then range (acts w (r :: hon)) else od) >>= _)
        cases c.join x.plan (ps ++ hos) (if od.isEmpty then range (acts w (r :: hon)) else od) <;> rfl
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
theorem or3 {α β γ δ} {a : Option (α × β × γ)} {b : Option (α × β × δ)} (h : a.map (fun r => (r.1, r.2.1)) = b.map (fun r => (r.1, r.2.1))) :
    OR (fun x y => y.1 = x.1 ∧ y.2.1 = x.2.1) a b := by
  cases a <;> cases b <;> first | exact .none | cases h | skip
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; exact .some ⟨h.1.symm, h.2.symm⟩
theorem w_plan (L : Y.Law priv Inv) (h : Ok priv Inv E w) (p d tip q tape) : Goal E0 w X (.plan p d tip q tape) := OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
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
    generalize hz : Y.part _ _ _ _ _ = z
    generalize hz' : c.part _ _ _ _ _ = z'
    have := or3 (a := z) (b := z') (by subst hz hz'; exact (L.part _ _ (h.load L p d).1 (h.at e).1).1)
    cases this with
    | none => exact .some (po (by simp only [put, map_append]; rfl))
    | @some x y r =>
      obtain ⟨pl, pt, dk⟩ := x; obtain ⟨_, _, dk'⟩ := y; obtain ⟨rfl, rfl⟩ := r
      refine .some ?_
      dsimp only
      rw [show ∀ l, align (c := c) l outs = align (c := Y.core) l outs from fun _ => by krfl]
      erw [put_names (w := { w with hkeys := hks }) (X := X), put_name]
      rw [L.unit dk' c.disk0]
      exact po (by simp only [put, World.save, map_append]; rfl) rfl rfl (fold_V ..)
theorem w_press (r to) : Goal E0 w X (.press r to) := OR.ite (by rw [put_len.1]; rfl) fun _ => .some (by
  rw [put_closed]
  generalize (w.plan? r).filter (·.closed) = x; rcases x with _ | x
  · exact po
  · dsimp only [Option.map_some]
    rw [show device c E x.p (c.sreq x.plan x.p) = device Y.core E x.p (c.sreq x.plan x.p) from rfl]
    generalize device Y.core E x.p (c.sreq x.plan x.p) = y; rcases y with _ | ⟨D, ss⟩
    · exact po
    · exact po (by simp only [put, map_set]; rfl))
theorem w_prove (L : Y.Law priv Inv) (h : Ok priv Inv E w) (r d tip fee dp help) : Goal E0 w X (.prove r d tip fee dp help) := OR.img (put_node tip) fun n e =>
    OR.same fun an _ => OR.img (put_node an) fun na _ => OR.guard .rfl fun _ => by
  refine .some ?_
  generalize ha : (Option.filter _ (w.plan? r) >>= _ : Option (World Y.core × PackRec Y.core)) = a
  generalize hb : (Option.filter _ ((put w _).plan? r) >>= _ : Option (World c × PackRec c)) = b
  have : OR (fun x y => y = (put x.1 X, reK x.2) ∧ x.1.view = w.view) a b := by
    subst ha hb
    refine OR.img (put_filter (w := w) (X := X) r (·.txid.isSome)) fun x _ => ?_
    refine OR.img (put_packs help) fun hs _ => ?_
    dsimp only; simp only [map_map, flatMap_map, put_run', put_disk]
    refine OR.bind (or3 (L.prove _ _ _ _ _ _ (h.load L x.p d).1 (h.at e).1).1) fun ⟨k, st, dk⟩ ⟨_, _, dk'⟩ _ _ ⟨r1, r2⟩ => ?_
    dsimp only at r1 r2 ⊢; subst r1 r2
    exact OR.same fun _ _ => OR.same fun _ _ => .some ⟨by erw [put_name, put_save L.unit]; rfl, rfl⟩
  rw [put_len.2.1]
  cases this with
  | none => exact po (by simp only [put, map_append]; rfl)
  | some z => obtain ⟨rfl, z⟩ := z; exact po (by simp only [put, map_append]; rfl) rfl rfl z
theorem w_send (v to) : Goal E0 w X (.send v to) := by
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
theorem w_block {th tip b tab held packs hon} :
    Po th w.view X (addBlock E w tip b tab held packs hon) (addBlock E (put w X) tip b tab held packs hon) := by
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
theorem w_agg (a tip op args) : Goal E0 w X (.agg a tip op args) := OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
  refine .some ?_
  rw [put_len.2.1]
  generalize hs : (if args.any w.taint.contains = true then [w.packs.length] else []) ++ w.taint = s
  erw [hs]
  generalize ha : (mapM (m := Option) _ args >>= _ : Option (PackRec Y.core)) = y
  generalize hb : (mapM (m := Option) _ args >>= _ : Option (PackRec c)) = z
  have : OR (fun x y => y = reK x) y z := by
    subst ha hb
    refine OR.img (put_packs (w := { w with taint := s }) (X := X) args) fun ks _ => ?_
    have q := fun k t st => put_run' (w := { w with taint := s }) (X := X) (E0 := E0) (k := k) (held := []) st t
    cases op <;> (
      simp only [map_map, flatMap_map, all_map, find?_map, head?_map, Option.map_map, ← map_take, ← apply_ite (List.map reK)]
      refine OR.same fun an _ => OR.same fun ⟨k, st⟩ _ => OR.guard .rfl fun _ => ?_
      erw [q]; exact OR.same fun _ _ => .some rfl)
  cases this with
  | none => exact po (by simp only [put, map_append]; rfl)
  | some z => subst z; exact po (by simp only [put, map_append]; rfl)
theorem fold_sub {l k : List W} (h : l ⊆ k) : l.foldl (fun l x => if l.contains x then l else x :: l) k = k := by
  induction l with
  | nil => rfl
  | cons x r ih => rw [foldl_cons, ite_eq_left (contains_iff_mem.2 (h (mem_cons_self ..)))]; exact ih fun _ m => h (mem_cons_of_mem _ m)
theorem step_sim (L : Y.Law priv Inv) (h : Ok priv Inv E w) (m) : Goal E0 w X m := by
  cases m with
  | plan => exact w_plan L h .. | join => exact w_join .. | press => exact w_press .. | prove => exact w_prove L h .. | send => exact w_send ..
  | agg => exact w_agg ..
  | nop => exact .some po
  | part r => exact OR.ite rfl fun _ => .some (by rw [put_plan]; cases w.plan? r <;> exact po)
  | pressX p s =>
    exact OR.guard .rfl fun _ => by
      rw [show device c E p s = device Y.core E p s from rfl]
      generalize device Y.core E p s = y; rcases y with _ | ⟨D, ss⟩ <;> exact .some po
  | job r tip _ _ to =>
    exact OR.img (put_node tip) fun n e => OR.same fun an _ => by
      rw [put_closed]; generalize (w.plan? r).filter (·.closed) = x
      cases x <;> cases sees E to <;> exact .some po
  | ask a i d tip pol to =>
    exact OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
      have ld := (h.load L a.1 d).1
      rw [put_note, put_disk]; generalize diskOf w a.1 d = dk at ld ⊢; obtain ⟨dk, tab⟩ := dk; refine .some ?_
      rw [show credited (put w X) (reN n) a = credited w n a from rfl]
      generalize hy : (noteAt w i).filter _ = y; try erw [hy]
      rcases y with _ | y
      · exact po (sv' L rfl)
      · have := (L.ask (a, y) pol (pol.extend.bind fun j => (w.asks[j]?).bind (·.2)) (E0.coin w.t) ld (h.at e).1).1
        dsimp only [Option.bind_some]
        generalize hz : Y.ask _ _ _ _ _ _ _ = z at this
        generalize hz' : c.ask _ _ _ _ _ _ _ = z' at this
        erw [hz, hz']
        rcases z with _ | ⟨q, dk⟩ <;> rcases z' with _ | ⟨q', dk'⟩ <;> cases this <;>
          exact po (sv' L rfl)
  | serve s d tip =>
    exact OR.same fun ⟨p, q⟩ _ => OR.img (put_node tip) fun n e => by
      dsimp only; rw [put_len.2.1, put_disk, L.unit (c.absorb ..) c.disk0]; erw [put_run', put_run']
      exact .some (po (by simp only [put, World.save, map_append, map_cons, map_nil, Option.map_bind, Option.map_map, Function.comp_def]; rfl))
  | answer a d tip =>
    exact OR.same fun s _ => OR.guard .rfl fun _ => OR.same fun ⟨p, _⟩ _ => OR.img (put_node tip) fun n _ => by
      erw [put_runK (b := w.K)]; rw [put_disk]; exact OR.same fun _ _ => .some (po (put_save L.unit ..))
  | mine tip vs =>
    exact OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
      rw [put_packs]
      cases u : vs.mapM w.pack? with
      | none => exact .some po
      | some ks => dsimp only [Option.map_some]; simp only [map_map, flatMap_map]; exact .some w_block
  | forge tip b st => exact OR.guard .rfl fun _ => by erw [put_runK (b := w.K)]; exact OR.same fun _ _ => .some w_block
  | offer p st =>
    exact OR.guard .rfl fun _ => by
      erw [put_runK (b := w.K)]; exact OR.same fun _ _ => .some (po (by simp only [put, map_append, length_map]; rfl) (by simp only [put_planOf, put_verOf, put_len.2.1]))
  | deliver a n tip => exact OR.guard (by rw [put_len.2.2]; rfl) fun _ => by erw [put_chg, put_name]; exact .some (po rfl (by rw [put_nm] <;> rfl) (z := by obtain ⟨_, e⟩ := chg_eq w [sv n]; rw [e]; rfl))
  | credit a i d tip =>
    exact OR.img (put_node tip) fun n e => by
      have ld := (h.load L a.1 d).1
      rw [put_note, put_disk, show inboxAt (put w X) a.1 (reN n) = inboxAt w a.1 n from rfl]
      generalize diskOf w a.1 d = dk at ld ⊢; obtain ⟨dk, tab⟩ := dk
      dsimp +instances only
      generalize hy : (noteAt w i).filter _ = y; try erw [hy]
      generalize hz : Option.getD _ (false, dk) = z
      generalize hz' : Option.getD _ (false, c.disk0) = z'
      have : z.1 = z'.1 := by
        subst hz hz'; cases y; rfl; exact L.acceptAny _ _ ld (h.at e).1
      obtain ⟨b, _⟩ := z; obtain ⟨_, _⟩ := z'; cases this
      cases b <;> cases i <;> exact .some (po (sv' L rfl))
  | reveal x =>
    exact OR.ite rfl fun _ => by
      cases x with
      | note i => exact .some (by rw [put_note]; exact po)
      | plan r => refine .some ?_; rw [put_closed]; generalize (w.plan? r).filter (·.closed) = x; cases x <;> exact po
      | disk p d =>
        exact .some ⟨_, (_, _), by rw [put_disk]; rfl, rfl⟩
      | _ => exact .some po
theorem run_sim (L : Y.Law priv Inv) : ∀ (ms : List (Move Y.core)) {w : World Y.core} (h : Ok priv Inv E w) (X),
    OR (fun v v' => Ok priv Inv E v ∧ ∃ X', v' = put v X') (run E w ms) (run E (put w X) (ms.map reM))
  | [], _, h, X => .some ⟨h, X, rfl⟩
  | m :: r, w, h, X => by
    simp only [run, map_cons, foldlM_cons]
    exact OR.bind (step_sim (X := X) L h m) fun v _ e _ ⟨d, Z, q, vw⟩ => q ▸ run_sim L r (step_ok L h e) Z
theorem win_K {mde g} (hg : g.classI = true) : win mde E (put w X) g = win mde E (HostCore.put w X.2) g := by
  cases g <;> first | cases hg; done | krfl
end LedgerRules.HostCore.StolenDiskClass
