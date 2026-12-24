import LedgerRules.TwoOrderRuns
import HostLayer.CachedCore
/-! The world of a cached core with its disks erased (put; X: the view), and what it keeps (Ok). -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.HostCore
open List LedgerRules.Criterion LedgerRules.Criterion.TwoOrders
variable {W : Type}
variable {c : Core W} {Y : Cached c}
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
    taint := w.taint, sent := w.sent, got := w.got, disks := w.disks.map fun y => (y.1, c.disk0, y.2.2), inbox := w.inbox, credits := w.credits, names := w.names.map reA,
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
theorem put_disk (p d) : diskOf (put w X) p d = (c.disk0, (diskOf w p d).2) := by
  unfold diskOf; split; rfl
  simp only [put, filter_map, getElem?_map, Function.comp_def]; cases (w.disks.filter (·.1 == p))[d - 1]? <;> rfl
theorem put_save (u : ∀ a b : c.Disk, a = b) (p d d' t) : (put w X).save p d' t = put (w.save p d t) X := by
  rw [u d' c.disk0]; simp only [put, World.save, map_append]; rfl
theorem put_run' {k held} (st t) : runSteps E (put w X) k held t st = runSteps E w k held t st := put_run rfl st t
def theft : Move c → Bool | .reveal (.disk ..) => true | _ => false
def joined (w : World c) (r : Nat) : Prop := ∃ a b d e, Ev.join r a b d e ∈ w.ev
/-- a word that the coalition has or, if priv, that p's notes, joined plans and the packs give -/
def Given (priv : Bool) (w : World c) (p : Nat) (x : W) : Prop := x ∈ w.K ∨ priv = true ∧
  ((∃ y ∈ w.inbox, y.1.1 = p ∧ x ∈ (c.docNote y.2.1).words) ∨ (∃ r y, w.plan? r = some y ∧ y.p = p ∧ joined w r ∧ x ∈ (c.docPlan y.plan).words) ∨
   ∃ v k, w.pack? v = some k ∧ x ∈ (c.docPack k.pack).words)
structure Ok (priv : Bool) (Inv : (Acct → c.PK) → Y.D → Prop) (E : Env W) (w : World Y.core) : Prop where
  node : ∀ n ∈ w.nodes, Valid c n.chain n.st ∧ blkW c n.chain ⊆ w.K
  disk : ∀ y ∈ w.disks, Inv (keys c E y.1) y.2.1 ∧ ∀ x ∈ (Y.doc y.2.1).words, Given priv w y.1 x
  shut : ∀ r y, w.plan? r = some y → (y.closed = true ∨ y.txid.isSome = true) → joined w r
variable {priv : Bool} {Inv : (Acct → c.PK) → Y.D → Prop}
theorem Ok.load (L : Y.Law priv Inv) (h : Ok priv Inv E w) (p d) :
    Inv (keys c E p) (diskOf w p d).1 ∧ ∀ x ∈ (Y.doc (diskOf w p d).1).words, Given priv w p x := by
  have z : Inv (keys c E p) Y.d0 ∧ ∀ x ∈ (Y.doc Y.d0).words, Given priv w p x := ⟨L.inv0 _, by rw [L.bare.2]; nofun⟩
  unfold diskOf; split; exact z
  cases e : (w.disks.filter (·.1 == p))[d - 1]? with
  | none => exact z
  | some y => have m := mem_filter.1 (mem_of_getElem? e); have := h.disk y m.1; rw [eq_of_beq m.2] at this; exact this
theorem Ok.at (h : Ok priv Inv E w) {t : Nat} {n} (e : w.nodes[t]? = some n) : Valid c n.chain n.st ∧ blkW c n.chain ⊆ w.K := h.node n (mem_of_getElem? e)
theorem Ok.start : Ok priv Inv E (World.start Y.core) :=
  ⟨fun n m => by obtain rfl := mem_singleton.1 m; exact ⟨.nil, nofun⟩, nofun, fun r y e => by simp [World.plan?, World.start] at e⟩
theorem put_start : put (World.start Y.core) [] = World.start c := rfl
/-- after one move: the erased world again; the view grows by one entry, the same unless a disk is stolen -/
def Po (th : Bool) (k X : List (Doc W)) (v : World Y.core) (v' : World c) : Prop :=
  ∃ d d', v' = put v (d' :: X) ∧ v.view = d :: k ∧ (th = false → d' = d)
abbrev Goal (E : Env W) (w : World Y.core) (X : List (Doc W)) (m : Move Y.core) : Prop :=
  OR (Po (theft m) w.view X) (step E w m) (step E (put w X) (reM m))
end LedgerRules.HostCore
