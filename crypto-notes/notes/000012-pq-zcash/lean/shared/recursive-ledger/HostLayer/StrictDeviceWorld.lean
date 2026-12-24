import LedgerRules.TwoOrderRuns
import LedgerRules.GameMeaning
/-! A core with a stricter device: its world as a world of the first core (put; X: the view). -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.StrictDevice
open List LedgerRules.Criterion LedgerRules.Criterion.TwoOrders
variable {W : Type}
/-- sg: the new device; sp: a request with the same words on which the old device answers as the new one -/
structure Swap (c : Core W) where
  sg : W → c.SReq → Option (Display c.Note W × List (W × W))
  sp : c.SReq → c.SReq
@[reducible] def Swap.core {c : Core W} (Y : Swap c) : Core W := { c with sign := Y.sg }
variable {c : Core W} {Y : Swap c}
@[reducible] def reX (x : Exec Y.core) : Exec c := ⟨x.head, x.mv, x.node, x.epoch, x.planned⟩
@[reducible] def reN (n : Node Y.core) : Node c := ⟨n.path, n.chain, n.st, n.exec.map reX, n.clean⟩
@[reducible] def reP (x : PlanRec Y.core) : PlanRec c :=
  ⟨x.p, x.tip, x.req, x.plan, x.part, x.outs, x.seeds, x.closed, x.alone, x.mixed, x.txid, x.sigs, x.id⟩
@[reducible] def reA (y : Name Y.core) : Name c := ⟨y.nid, y.note, y.src, y.ref⟩
def reM : Move Y.core → Move c
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a (Y.sp b) | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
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
  ∃ d d', v' = put v (d' :: X) ∧ v.view = d :: k
abbrev Goal (E : Env W) (w : World Y.core) (X : List (Doc W)) (m : Move Y.core) : Prop :=
  OR (Po w.view X) (step E w m) (step E (put w X) (reM m))
end LedgerRules.StrictDevice
