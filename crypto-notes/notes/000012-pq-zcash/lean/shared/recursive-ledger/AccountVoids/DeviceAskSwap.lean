import LedgerRules.TwoOrderRuns
import LedgerRules.GameMeaning
/-! Another device and another ask; the views stay EQUAL while no hostile press and no changed ask is played. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.OtherDevice
open List LedgerRules.Criterion LedgerRules.Criterion.TwoOrders
variable {W : Type}
/-- sg: the new device; sp: a request with the same words on which the old device answers as the new one -/
structure Swap (c : Core W) where
  sg : W → c.SReq → Option (Display c.Note W × List (W × W))
  sp : c.SReq → c.SReq
  ak : (Acct → c.PK) → c.Disk → List c.Blk → Acct × c.Note → Pol → Option c.Ask → (Nat → W) → Option (c.Ask × c.Disk)
@[reducible] def Swap.core {c : Core W} (Y : Swap c) : Core W := { c with sign := Y.sg, ask := Y.ak }
variable {c : Core W} {Y : Swap c}
@[reducible] def reX (x : Exec Y.core) : Exec c := ⟨x.head, x.mv, x.node, x.epoch, x.planned⟩
@[reducible] def reN (n : Node Y.core) : Node c := ⟨n.path, n.chain, n.st, n.exec.map reX, n.clean⟩
@[reducible] def reP (x : PlanRec Y.core) : PlanRec c :=
  ⟨x.p, x.tip, x.req, x.plan, x.part, x.outs, x.seeds, x.closed, x.alone, x.mixed, x.txid, x.sigs, x.id⟩
@[reducible] def reA (y : Name Y.core) : Name c := ⟨y.nid, y.note, y.src, y.ref⟩
def reM : Move Y.core → Move c
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a b | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
  | .send a b => .send a b | .agg a b d e => .agg a b d e | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d
  | .answer a b d e f => .answer a b d e f | .mine a b => .mine a b | .forge a b d => .forge a b d | .offer a b => .offer a b
  | .deliver a b d => .deliver a b d | .credit a b d e => .credit a b d e | .reveal x => .reveal x | .nop => .nop
@[reducible] def reK (k : PackRec Y.core) : PackRec c := ⟨k.pack, k.tab, k.plan, k.tip, k.anchor, k.hon, k.was, k.oks, k.rel⟩
def put (w : World Y.core) (X : List (Doc W)) : World c :=
  { t := w.t, nodes := w.nodes.map reN, log := w.log, presses := w.presses, K := w.K, KF := w.KF, KS := w.KS, view := X, ev := w.ev,
    plans := w.plans.map (·.map reP), packs := w.packs.map (·.map reK), asks := w.asks, heard := w.heard, hkeys := w.hkeys, KC := w.KC,
    taint := w.taint, sent := w.sent, got := w.got, disks := w.disks, inbox := w.inbox, credits := w.credits, names := w.names.map reA,
    bad := w.bad, paks := w.paks, refused := w.refused }
variable [DecidableEq W] {w : World Y.core} {X : List (Doc W)} {E : Env W}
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
theorem fair0_put (mde) : fair0 mde (put w X) = fair0 mde w := by
  have : ∀ n, seedsOn (put w X) (reN n) = seedsOn w n := fun n => by simp only [seedsOn, put_plansOf, flatMap_map]; rfl
  unfold fair0; simp only [show (put w X).nodes = w.nodes.map reN from rfl, all_map, Function.comp_def, this]; rfl
theorem fair_put (mde) : fair mde (put w X) = fair mde w := by
  unfold fair; simp only [fair0_put, show (put w X).nodes = w.nodes.map reN from rfl, all_map, Function.comp_def]; rfl
theorem put_disk (p d) : diskOf (put w X) p d = diskOf w p d := rfl
theorem put_run' {k held} (st t) : runSteps E (put w X) k held t st = runSteps E w k held t st := put_run rfl st t
variable (Y E) in
/-- Gd: worlds of the first core in which honest requests get one answer from both devices -/
structure Swap.Law (Gd : World c → Prop) : Prop where
  sg : ∀ sd q, Y.sg sd q = c.sign sd (Y.sp q)
  ws : ∀ q, (c.docSReq (Y.sp q)).words = (c.docSReq q).words
  start : Gd (World.start c)
  step : ∀ {w m v}, Gd w → step E w m = some v → Gd v
  got : ∀ {w} a, Gd w → Gd { w with got := w.got ++ a }
  shut : ∀ {w r x}, Gd w → w.plan? r = some x → x.closed = true → Y.sp (c.sreq x.plan x.p) = c.sreq x.plan x.p
  join : ∀ {w r x l od pl}, Gd w → w.plan? r = some x → (∀ a b d e, Ev.join r a b d e ∉ w.ev) → c.join x.plan l od = some pl → Y.sp (c.sreq pl x.p) = c.sreq pl x.p
def Ok (Gd : World c → Prop) (w : World Y.core) : Prop := ∃ X, Gd (put w X)
variable {Gd : World c → Prop}
theorem Ok.shut (L : Y.Law E Gd) (h : Ok Gd w) {r x} (e : w.plan? r = some x) (k : x.closed = true) (sd) : Y.sg sd (c.sreq x.plan x.p) = c.sign sd (c.sreq x.plan x.p) :=
  let ⟨_, h⟩ := h; (L.sg ..).trans (congrArg _ (L.shut (r := r) (x := reP x) h (by rw [put_plan, e]; rfl) k))
theorem put_start : put (World.start Y.core) [] = World.start c := rfl
/-- after one move: the erased world again; the view grows by one entry -/
def Po (k X : List (Doc W)) (v : World Y.core) (v' : World c) : Prop :=
  ∃ d, v' = put v (d :: X) ∧ v.view = d :: k
abbrev Goal (E : Env W) (w : World Y.core) (X : List (Doc W)) (m : Move Y.core) : Prop :=
  OR (Po w.view X) (step E w m) (step E (put w X) (reM m))
end LedgerRules.OtherDevice
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.OtherDevice
open List LedgerRules.Criterion LedgerRules.Criterion.TwoOrders
variable {W : Type} [DecidableEq W] {c : Core W} {Y : Swap c} {w : World Y.core} {X : List (Doc W)} {E : Env W}
  {Gd : World c → Prop}
theorem po {k u' e e' d d'} {u : World Y.core} (a : u' = put u X := by rfl) (b : e' = e := by rfl) (g : d' = d := by rfl)
    (z : u.view = k := by rfl) : Po k X (World.emit u e d) (World.emit u' e' d') := ⟨d, by rw [a, b, g]; rfl, by rw [← z]; rfl⟩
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
theorem step_sim (L : Y.Law E Gd) (h : Ok Gd w) (m) (o : match m with | .pressX .. => False | .ask .. => Y.ak = c.ask | _ => True) : Goal E w X m := by
  cases m with
  | plan => exact w_plan .. | join => exact w_join L h .. | press => exact w_press L h .. | prove => exact w_prove .. | send => exact w_send ..
  | agg => exact w_agg ..
  | nop => exact .some po
  | part r => exact OR.ite rfl fun _ => .some (by rw [put_plan]; cases w.plan? r <;> exact po)
  | pressX p s => exact o.elim
  | job r tip _ _ to =>
    exact OR.img (put_node tip) fun n e => OR.same fun an _ => by
      rw [put_closed]; generalize (w.plan? r).filter (·.closed) = x
      cases x <;> cases sees E to <;> exact .some po
  | ask a i d tip pol to =>
    exact OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
      rw [put_note]; obtain ⟨_, _, _⟩ := Y; cases o; exact .some po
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
end LedgerRules.OtherDevice
