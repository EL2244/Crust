import DevicePrivacy.LedgerRules.WireFormMoveLemmas
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Other wire forms and a further check on blocks. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Criterion.TwoOrders.WireForms.BlockCheck
open List
variable {W : Type}
/-- chk: the check; a block that fails it is played as junk b, which apply refuses; un undoes that. A pack that fails door claims the fact bad. -/
structure AltR (c : Core W) extends Alt c where
  chk : c.Blk → Bool
  (junk un : c.Blk → c.Blk)
  door : c.Pack → Bool
  bad : c.Fact
@[reducible] def rj (c : Core W) (F : AltR c) : Core W := { c with
  docPack := F.docPack, docBlk := F.docBlk, mkBlk := F.mkBlk, agg := F.agg, apply := fun s b => if F.chk b then c.apply s b else none
  claims := fun k => (if F.door k then (c.claims k).1 else [F.bad], (c.claims k).2) }
variable {c : Core W} {F : Alt c} (F' : AltR c)
@[reducible] def reX (x : Exec (alt c F)) : Exec (rj c F') := ⟨x.head, x.mv, x.node, x.epoch, x.planned⟩
@[reducible] def reN (n : Node (alt c F)) : Node (rj c F') := ⟨n.path, n.chain, n.st, n.exec.map (reX F'), n.clean⟩
@[reducible] def reP (x : PlanRec (alt c F)) : PlanRec (rj c F') :=
  ⟨x.p, x.tip, x.req, x.plan, x.part, x.outs, x.seeds, x.closed, x.alone, x.mixed, x.txid, x.sigs, x.id⟩
@[reducible] def reA (y : Name (alt c F)) : Name (rj c F') := ⟨y.nid, y.note, y.src, y.ref⟩
def reM : Move (alt c F) → Move (rj c F')
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a b | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
  | .send a b => .send a b | .agg a b d e => .agg a b d e | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d
  | .answer a b d e f => .answer a b d e f | .mine a b => .mine a b | .forge a b d => .forge a (F'.un b) d | .offer a b => .offer a b
  | .deliver a b d => .deliver a b d | .credit a b d e => .credit a b d e | .reveal x => .reveal x | .nop => .nop
@[reducible] def reK (k : PackRec (alt c F)) : PackRec (rj c F') := ⟨k.pack, k.tab, k.plan, k.tip, k.anchor, k.hon, k.was, k.oks, k.rel⟩
def put (w : World (alt c F)) (X : List W × List (Doc W)) : World (rj c F') :=
  { t := w.t, nodes := w.nodes.map (reN F'), log := w.log, presses := w.presses, K := X.1, KF := w.KF, KS := w.KS, view := X.2, ev := w.ev,
    plans := w.plans.map (·.map (reP F')), packs := w.packs.map (·.map (reK F')), asks := w.asks, heard := w.heard, hkeys := w.hkeys, KC := w.KC,
    taint := w.taint, sent := w.sent, got := w.got, disks := w.disks, inbox := w.inbox, credits := w.credits, names := w.names.map (reA F'),
    bad := w.bad, paks := w.paks, refused := w.refused }
variable {F'} [DecidableEq W] {w : World (alt c F)} {X : List W × List (Doc W)} {E : Env W}
theorem put_plan (r) : (put F' w X).plan? r = (w.plan? r).map (reP F') := by
  simp only [World.plan?, put, getElem?_map]; rcases w.plans[r]? with _ | _ | _ <;> rfl
theorem put_note (i) : noteAt (put F' w X) i = noteAt w i := by
  cases i <;> simp only [noteAt, put_plan]
  · cases w.plan? _ <;> rfl
  · cases w.plan? _ <;> rfl
  · rfl
theorem put_planOf (i) : planOf (put F' w X) i = planOf w i := by
  simp only [planOf, put, findIdx?_map]; congr 1; funext x; cases x <;> rfl
theorem put_planL : (put F' w X).planL = w.planL.map (Prod.map (reP F') id) := by
  simp only [World.planL, put, zipIdx_map, filterMap_map, map_filterMap]; congr 1; funext ⟨x, _⟩; cases x <;> rfl
theorem put_plansOf (i) : plansOf (put F' w X) i = (plansOf w i).map (Prod.map (reP F') id) := by
  simp only [plansOf, put_planL, filter_map]; rfl
theorem put_madeBy (h) : madeBy (put F' w X) h = madeBy w h := by simp only [madeBy, put_plansOf, flatMap_map]; rfl
theorem put_owed (ts) : owed E (put F' w X) ts = owed E w ts := by simp only [owed, put_madeBy]; rfl
theorem put_nmS (s) : nmS E (put F' w X) s = nmS E w s := by
  have a : ∀ i : Nat, ((put F' w X).names[i]?).bind (·.note) = (w.names[i]?).bind (·.note) ∧ ((put F' w X).names[i]?).bind (·.src) = (w.names[i]?).bind (·.src) ∧
      ((put F' w X).names[i]?).bind (·.ref) = (w.names[i]?).bind (·.ref) := fun i => by
    simp only [put, getElem?_map]; cases w.names[i]? <;> exact ⟨rfl, rfl, rfl⟩
  have b : ∀ p : Name (rj c F') → Bool, (put F' w X).names.findIdx p = w.names.findIdx (p ∘ reA F') := fun p => by simp only [put, findIdx_map]
  have b' : ∀ p : Name (rj c F') → Bool, (put F' w X).names.findIdx? p = w.names.findIdx? (p ∘ reA F') := fun p => by simp only [put, findIdx?_map]
  simp only [nmS, a, b, b']; krfl
theorem names_re (xs : List (Name (alt c F))) {w' : World (rj c F')} (h : w'.names = w.names.map (reA F')) :
    (w'.nameS (xs.map (reA F'))).names = (w.nameS xs).names.map (reA F') := by
  simp only [World.nameS, h]
  generalize w.names = s
  induction xs generalizing s with
  | nil => rfl
  | cons x r ih =>
    rw [map_cons, foldl_cons, foldl_cons, ← ih]; congr 1
    rw [any_map]; show ite (s.any (·.nid == x.nid) = true) _ _ = _
    split
    · rw [map_map, map_map]; congr 1; funext y; show ite ((y.nid == x.nid) = true) _ _ = reA F' (ite _ _ _); split <;> rfl
    · rw [map_append]; rfl

theorem put_nm : nm E (put F' w X) = nm E w := funext fun _ => put_nmS _
theorem put_filter (r) (p : PlanRec (rj c F') → Bool) : ((put F' w X).plan? r).filter p = ((w.plan? r).filter (p ∘ reP F')).map (reP F') := by
  rw [put_plan]; cases w.plan? r with | none => rfl | some x => simp only [Option.map_some, Option.filter_some, Function.comp]; split <;> rfl
theorem put_closed (r) : ((put F' w X).plan? r).filter (·.closed) = ((w.plan? r).filter (·.closed)).map (reP F') := put_filter ..
theorem put_len : (put F' w X).plans.length = w.plans.length ∧ (put F' w X).packs.length = w.packs.length ∧ (put F' w X).nodes.length = w.nodes.length :=
  ⟨length_map _, length_map _, length_map _⟩
theorem put_node (i : Nat) : (put F' w X).nodes[i]? = (w.nodes[i]?).map (reN F') := getElem?_map
theorem put_pack (v) : (put F' w X).pack? v = (w.pack? v).map (reK F') := by
  simp only [World.pack?, put, getElem?_map]; rcases w.packs[v]? with _ | _ | _ <;> rfl
theorem put_packs : ∀ vs : List Nat, vs.mapM (put F' w X).pack? = (vs.mapM w.pack?).map (·.map (reK F'))
  | [] => rfl
  | v :: r => by rw [mapM_cons, mapM_cons, put_pack, put_packs r]; cases w.pack? v; rfl; cases r.mapM w.pack? <;> rfl
theorem put_verOf (x) : verOf (put F' w X) x = verOf w x := by
  have : (put F' w X).packL = w.packL.map (Prod.map (reK F') id) := by
    simp only [World.packL, put, zipIdx_map, filterMap_map, map_filterMap]; congr 1; funext ⟨x, _⟩; cases x <;> rfl
  simp only [verOf, this, find?_map, Option.map_map]; rfl
theorem put_nameS (xs) : (put F' w X).nameS (xs.map (reA F')) = put F' (w.nameS xs) X :=
  congrArg (fun s => { put F' w X with names := s }) (names_re (w' := put F' w X) xs rfl)
theorem put_name (ns a b) : (put F' w X).name ns a b = put F' (w.name ns a b) X := by
  have := put_nameS (w := w) (X := X) (F' := F') (ns.map fun n => ⟨c.nid n, some n, a, b⟩); rw [map_map] at this; exact this
theorem put_fold {α β} (r : α → β) {f g} (k : ∀ u x, g (put F' u X) (r x) = put F' (f u x) X) : ∀ (a : List α) (w : World (alt c F)),
    (a.map r).foldl g (put F' w X) = put F' (a.foldl f w) X
  | [], _ => rfl | x :: a, w => by rw [map_cons, foldl_cons, k, put_fold r k a]; rfl
theorem put_names {α} (f : α → List c.Note) (g : α → Option Nat) (k : α → Option NRef) (a : List α) : a.foldl (fun u x => u.name (f x) (g x) (k x)) (put F' w X) =
    put F' (a.foldl (fun u x => u.name (f x) (g x) (k x)) w) X := by
  have := put_fold (F := F) (F' := F') (X := X) id (g := fun u x => u.name (f x) (g x) (k x)) (fun _ _ => put_name ..) a w; rwa [map_id] at this
theorem fold_K {α} (f : α → List c.Note) (g : α → Option Nat) (k : α → Option NRef) (a : List α) (w : World (alt c F)) :
    (a.foldl (fun u x => u.name (f x) (g x) (k x)) w).K = w.K := by obtain ⟨_, e⟩ := fold_name (c := alt c F) f g k a w; rw [e]
theorem put_chg (ss) : (put F' w X).nameChg ss = put F' (w.nameChg ss) X := by
  unfold World.nameChg; rw [put_len.1]
  conv => lhs; rw [← map_id (range _)]
  refine put_fold id (fun u r => ?_) _ w
  conv => lhs; rw [← map_id ss]
  exact put_fold id (fun u s => by simp only [put_note]; exact put_name ..) ss u
theorem chg_names (w : World (alt c F)) (ss) : ∃ s, w.nameChg ss = { w with names := s } := fold_names (fun w _ => fold_names (fun _ _ => ⟨_, rfl⟩) _ w) _ w
theorem put_run {k k' held} (e : k'.map (can E) = k.map (can E)) : ∀ st t, runSteps E (put F' w X) k' held t st = runSteps E w k held t st := by
  have q : ∀ f : (Doc W → Bool) → Bool, (k'.all fun a => f (can E a)) = k.all fun a => f (can E a) := fun f => by
    have := congrArg (Option.all f) e; rwa [Option.all_map, Option.all_map] at this
  intro st; induction st with
  | nil => intro; rfl
  | cons s r ih => intro t; cases s with
    | own f x => rw [runSteps, runSteps, q fun a => a (c.docWit x) && a (c.docFact f)]; simp only [ih]; rfl
    | via op ps => rw [runSteps, runSteps, q fun a => a (c.docOp op) && ps.all fun f => a (c.docFact f)]; simp only [ih]; krfl
theorem put_runG {G k k' held} (e : ∀ x, G x → E.knows k' x = E.knows k x) : ∀ st, (∀ s ∈ st, StG (c := c) G s) → ∀ t,
    runSteps E (put F' w X) (some k') held t st = runSteps E w (some k) held t st := by
  intro st; induction st with
  | nil => intro _ _; rfl
  | cons s r ih =>
    intro g t; have ih := ih fun s m => g s (.tail _ m); have g := g s (.head _)
    cases s with
    | own f x => rw [runSteps, runSteps, Option.all_some, Option.all_some]; erw [can_on e g.1, can_on e g.2]; simp only [ih]; rfl
    | via op ps =>
      have : (ps.all fun f => can E k' (c.docFact f)) = ps.all fun f => can E k (c.docFact f) :=
        Bool.eq_iff_iff.2 (by rw [all_eq_true, all_eq_true]; exact forall₂_congr fun x m => by rw [can_on e (g.2 x m)])
      rw [runSteps, runSteps, Option.all_some, Option.all_some]; erw [can_on e g.1, this]; simp only [ih]; krfl
theorem fair_put (mde) : fair mde (put F' w X) = fair mde w := by
  have : ∀ n, seedsOn (put F' w X) (reN F' n) = seedsOn w n := fun n => by simp only [seedsOn, put_plansOf, flatMap_map]; rfl
  unfold fair fair0; simp only [show (put F' w X).nodes = w.nodes.map (reN F') from rfl, all_map, Function.comp_def, this]; rfl
def D2 (F : Alt c) (F' : AltR c) (i : Doc W) (e : Ev) (d d' : Doc W) (j : Bool) : Prop := if j then ∃ u b st, F'.chk b = false ∧
  i = .tup 3 [u, F.docBlk (F'.junk b), st] ∧ d = .list [u, F.docBlk (F'.junk b)] ∧ d' = .list [u, F'.docBlk b] else DE F F'.toAlt i e d d'
def isJ (F' : AltR c) : Move (alt c F) → Bool | .forge _ b _ => !F'.chk b | _ => false
def Po (j : Bool) (k : List W) (X : List W × List (Doc W)) (i : Doc W) (v : World (alt c F)) (v' : World (rj c F')) : Prop :=
  ∃ u e d d', v = World.emit u e d ∧ v' = (put F' u X).emit e d' ∧ D2 F F' i e d d' j ∧ u.K = k
theorem po {k i u' e e' d d'} {u : World (alt c F)} (a : u' = put F' u X := by rfl) (b : e' = e := by rfl) (g : DE F F'.toAlt i e d d' := by exact .same trivial)
    (z : u.K = k := by rfl) : Po false k X i (World.emit u e d) (World.emit u' e' d') := ⟨u, e, d, d', rfl, by rw [a, b], g, z⟩
abbrev Goal (F' : AltR c) (E : Env W) (w : World (alt c F)) (X : List W × List (Doc W)) (m : Move (alt c F)) : Prop :=
  OR (Po (isJ F' m) w.K X m.input) (step E w m) (step E (put F' w X) (reM F' m))
theorem w_join (k : can E X.1 = can E w.K) (r hon hos od) : Goal F' E w X (.join r hon hos od) := OR.guard (by rw [put_len.1]; erw [k]; rfl) fun _ => by
  have a : (fun i => ((put F' w X).plan? i).map (·.part)) = fun i => (w.plan? i).map (·.part) := funext fun i => by
    rw [put_plan]; cases w.plan? i <;> rfl
  refine .some ?_
  rw [a, put_plan]
  generalize hy : (w.plan? r >>= _ : Option (PlanRec (alt c F))) = y
  generalize hz : ((w.plan? r).map (reP F') >>= _ : Option (PlanRec (rj c F'))) = z
  obtain rfl : z = y.map (reP F') := by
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
  rw [show (y.map (reP F')).toList.flatMap (·.outs.zipIdx) = y.toList.flatMap (·.outs.zipIdx) by cases y <;> rfl]
  erw [put_names]
  generalize hv : foldl _ w _ = v
  rw [put_plan]
  refine po ((fun (a : World (rj c F')) (b : World (alt c F)) (e : a = put F' b X) => (by rw [e, put_note, put_name] : a.name (noteAt a (.chg r 0)).toList (some r) (some (.chg r 0)) =
    put F' (b.name (noteAt b (.chg r 0)).toList (some r) (some (.chg r 0))) X)) _ _ ?_) (by cases y <;> rfl) (.same trivial) (hv ▸ fold_K ..)
  rw [show (((v.plan? r).map (reP F')).toList.map fun x => (x.tip, x.req)) = (v.plan? r).toList.map fun x => (x.tip, x.req) by cases v.plan? r <;> rfl,
    show (y.map (reP F')).isNone = y.isNone by cases y <;> rfl]
  simp only [put, map_set]
end DevicePrivacy.LedgerRules.Criterion.TwoOrders.WireForms.BlockCheck
