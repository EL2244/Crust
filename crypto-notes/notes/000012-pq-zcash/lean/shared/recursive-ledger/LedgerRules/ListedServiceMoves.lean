import LedgerRules.WireFormMoveLemmas
/-! Other asks and a service: one move of the recursive design and of the recursive design with lists. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders.WireForms.ListedAsks
open List
variable {W : Type}
structure Sv (c : Core W) where
  Ask : Type
  doc : Ask → Doc W
  want : Ask → List (Nat × W)
  ask : (Acct → c.PK) → List c.Blk → Acct × c.Note → Pol → (Nat → W) → Ask
  serve : List c.Blk → Ask → Steps c
  nd : c.Fact → Bool     -- no item of public data
@[reducible] def ls (c : Core W) (F : Sv c) : Core W := { c with
  Ask := F.Ask, docAsk := F.doc, want := F.want, ask := fun k d ch y pl _ co => some (F.ask k ch y pl co, d), serve := fun ch q _ => (F.serve ch q, none) }
structure XX (c : Core W) (F : Sv c) where
  K : List W
  view : List (Doc W)
  asks : List (Nat × Option F.Ask)
  disks : List (Nat × c.Disk × Tab c)
variable {c : Core W} (F' : Sv c)
@[reducible] def reX (x : Exec c) : Exec (ls c F') := ⟨x.head, x.mv, x.node, x.epoch, x.planned⟩
@[reducible] def reN (n : Node c) : Node (ls c F') := ⟨n.path, n.chain, n.st, n.exec.map (reX F'), n.clean⟩
@[reducible] def reP (x : PlanRec c) : PlanRec (ls c F') :=
  ⟨x.p, x.tip, x.req, x.plan, x.part, x.outs, x.seeds, x.closed, x.alone, x.mixed, x.txid, x.sigs, x.id⟩
@[reducible] def reA (y : Name c) : Name (ls c F') := ⟨y.nid, y.note, y.src, y.ref⟩
def reM : Move c → Move (ls c F')
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a b | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
  | .send a b => .send a b | .agg a b d e => .agg a b d e | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d
  | .answer a b d e f => .answer a b d e f | .mine a b => .mine a b | .forge a b d => .forge a b d | .offer a b => .offer a b
  | .deliver a b d => .deliver a b d | .credit a b d e => .credit a b d e | .reveal x => .reveal x | .nop => .nop
@[reducible] def reK (k : PackRec c) : PackRec (ls c F') := ⟨k.pack, k.tab, k.plan, k.tip, k.anchor, k.hon, k.was, k.oks, k.rel⟩
def put (w : World c) (X : XX c F') : World (ls c F') :=
  { t := w.t, nodes := w.nodes.map (reN F'), log := w.log, presses := w.presses, K := X.1, KF := w.KF, KS := w.KS, view := X.2, ev := w.ev,
    plans := w.plans.map (·.map (reP F')), packs := w.packs.map (·.map (reK F')), asks := X.asks, heard := w.heard, hkeys := w.hkeys, KC := w.KC,
    taint := w.taint, sent := w.sent, got := w.got, disks := X.disks, inbox := w.inbox, credits := w.credits, names := w.names.map (reA F'),
    bad := w.bad, paks := w.paks, refused := w.refused }
variable {F'} [DecidableEq W] {w : World c} {X : XX c F'} {E : Env W}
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
  have b : ∀ p : Name (ls c F') → Bool, (put F' w X).names.findIdx p = w.names.findIdx (p ∘ reA F') := fun p => by simp only [put, findIdx_map]
  have b' : ∀ p : Name (ls c F') → Bool, (put F' w X).names.findIdx? p = w.names.findIdx? (p ∘ reA F') := fun p => by simp only [put, findIdx?_map]
  simp only [nmS, a, b, b']; krfl
theorem names_re (xs : List (Name c)) {w' : World (ls c F')} (h : w'.names = w.names.map (reA F')) :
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
theorem put_filter (r) (p : PlanRec (ls c F') → Bool) : ((put F' w X).plan? r).filter p = ((w.plan? r).filter (p ∘ reP F')).map (reP F') := by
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
theorem put_fold {α β} (r : α → β) {f g} (k : ∀ u x, g (put F' u X) (r x) = put F' (f u x) X) : ∀ (a : List α) (w : World c),
    (a.map r).foldl g (put F' w X) = put F' (a.foldl f w) X
  | [], _ => rfl | x :: a, w => by rw [map_cons, foldl_cons, k, put_fold r k a]; rfl
theorem put_names {α} (f : α → List c.Note) (g : α → Option Nat) (k : α → Option NRef) (a : List α) : a.foldl (fun u x => u.name (f x) (g x) (k x)) (put F' w X) =
    put F' (a.foldl (fun u x => u.name (f x) (g x) (k x)) w) X := by
  have := put_fold (F' := F') (X := X) id (g := fun u x => u.name (f x) (g x) (k x)) (fun _ _ => put_name ..) a w; rwa [map_id] at this
theorem put_chg (ss) : (put F' w X).nameChg ss = put F' (w.nameChg ss) X := by
  unfold World.nameChg; rw [put_len.1]
  conv => lhs; rw [← map_id (range _)]
  refine put_fold id (fun u r => ?_) _ w
  conv => lhs; rw [← map_id ss]
  exact put_fold id (fun u s => by simp only [put_note]; exact put_name ..) ss u
theorem chg_names (w : World c) (ss) : ∃ s, w.nameChg ss = { w with names := s } := fold_names (fun w _ => fold_names (fun _ _ => ⟨_, rfl⟩) _ w) _ w
theorem put_run {k k' held} (e : k'.map (can E) = k.map (can E)) : ∀ st t, runSteps E (put F' w X) k' held t st = runSteps E w k held t st := by
  have q : ∀ f : (Doc W → Bool) → Bool, (k'.all fun a => f (can E a)) = k.all fun a => f (can E a) := fun f => by
    have := congrArg (Option.all f) e; rwa [Option.all_map, Option.all_map] at this
  intro st; induction st with
  | nil => intro; rfl
  | cons s r ih => intro t; cases s with
    | own f x => rw [runSteps, runSteps, q fun a => a (c.docWit x) && a (c.docFact f)]; simp only [ih]; rfl
    | via op ps => rw [runSteps, runSteps, q fun a => a (c.docOp op) && ps.all fun f => a (c.docFact f)]; simp only [ih]; krfl
theorem fair_put (mde) : fair mde (put F' w X) = fair mde w := by
  have : ∀ n, seedsOn (put F' w X) (reN F' n) = seedsOn w n := fun n => by simp only [seedsOn, put_plansOf, flatMap_map]; rfl
  unfold fair fair0; simp only [show (put F' w X).nodes = w.nodes.map (reN F') from rfl, all_map, Function.comp_def, this]; rfl
def fl (F : Sv c) (y : Nat × c.Disk × Tab c) : Nat × Tab c := (y.1, y.2.2.filter (F.nd ·.1))
def Iv (w : World c) (X : XX c F') : Prop := X.asks.map (·.1) = w.asks.map (·.1) ∧ X.disks.map (fl F') = w.disks.map (fl F')
def Bk (w u : World c) : Prop := ∀ r < w.plans.length, ∀ y, u.plan? r = some y → ∃ x, w.plan? r = some x ∧ y.outs = x.outs
theorem Bk.rf {u : World c} (h : u.plans = w.plans := by rfl) : Bk w u := fun r _ y e => ⟨y, by rw [World.plan?, ← h]; exact e, rfl⟩
theorem Bk.app {u : World c} {z} (h : u.plans = w.plans ++ z := by rfl) : Bk w u := fun r l y e => ⟨y, by rwa [World.plan?, h, getElem?_append_left l] at e, rfl⟩
theorem Bk.set {u : World c} {r z} (k : ∀ y, z = some y → ∃ x, w.plan? r = some x ∧ y.outs = x.outs) (h : u.plans = w.plans.set r z := by rfl) : Bk w u := fun j l y e => by
  rw [World.plan?, h, getElem?_set] at e; split at e
  · subst j; rw [if_pos l] at e; exact k y e
  · exact ⟨y, e, rfl⟩
/-- the entries of the two views -/
def DD (F' : Sv c) (E : Env W) (w : World c) (d d' : Doc W) : Ev → Prop
  | .ask _ a _ i pol to true => ∃ ch m q, noteAt w i = some m ∧ (∀ dk ex, c.ask (keys c E a.1) dk ch (a, m) pol ex (E.coin w.t) = some (q, dk)) ∧
      d = shown E to (c.docAsk q) ∧ d' = shown E to (F'.doc (F'.ask (keys c E a.1) ch (a, m) pol (E.coin w.t)))
  | _ => d' = d
def Po (E : Env W) (w : World c) (X : XX c F') (v : World c) (v' : World (ls c F')) : Prop :=
  ∃ u e d d' A D, v = World.emit u e d ∧ v' = (put F' u ⟨X.K, X.view, A, D⟩).emit e d' ∧ DD F' E w d d' e ∧ Iv u ⟨X.K, X.view, A, D⟩ ∧ Bk w u
theorem po {u' : World (ls c F')} {e e' d d'} {u : World c} (i : Iv u ⟨X.K, X.view, u'.asks, u'.disks⟩) (a : u' = put F' u ⟨X.K, X.view, u'.asks, u'.disks⟩ := by rfl) (b : e' = e := by rfl)
    (g : DD F' E w d d' e := by exact rfl) (z : Bk w u := by exact .rf) : Po E w X (World.emit u e d) (World.emit u' e' d') := ⟨u, e, d, d', _, _, rfl, by rw [← a, b], g, i, z⟩
abbrev Goal (F' : Sv c) (E : Env W) (w : World c) (X : XX c F') (m : Move c) : Prop := OR (Po E w X) (step E w m) (step E (put F' w X) (reM F' m))
structure Law (F : Sv c) : Prop where
  dk : ∀ a b : c.Disk, a = b
  co : ∀ p n, c.closeOut p n = n
  ask : ∀ k ch y pl co, ∃ q, ∀ dk ex, c.ask k dk ch y pl ex co = some (q, dk)
  sv : ∀ ch q co, c.serve ch q co = ([], none)
  st : ∀ ch, ∀ s ∈ c.store ch, ∃ f x, s = .own f x ∧ F.nd f = false
  sub : ∀ ch q, F.serve ch q ⊆ c.store ch
  pv : ∀ a b ch p ss hs f d co z, c.prove a b ch p ss hs f d co = some z → ∀ s ∈ z.2.1, ∃ f x, s = .own f x
  cl : ∀ k, ∀ f ∈ (c.claims k).1, F.nd f = true
theorem disk_fl (i : Iv w X) (p d) : (diskOf (put F' w X) p d).2.filter (F'.nd ·.1) = (diskOf w p d).2.filter (F'.nd ·.1) := by
  unfold diskOf; split; rfl
  have k : ∀ l : List (Nat × c.Disk × Tab c), ((((l.filter (·.1 == p))[d - 1]?).map (·.2)).getD (c.disk0, [])).2.filter (F'.nd ·.1) =
      (((((l.map (fl F')).filter (·.1 == p))[d - 1]?).map (·.2)).getD []) := fun l => by
    rw [filter_map, getElem?_map]; show _ = (Option.map _ (Option.map _ (l.filter (·.1 == p))[d - 1]?)).getD []
    cases (l.filter (·.1 == p))[d - 1]? <;> rfl
  exact (k _).trans ((congrArg (fun l => (((filter (·.1 == p) l)[d - 1]?).map (·.2)).getD []) i.2).trans (k _).symm)
theorem Iv.save (i : Iv w X) {u : World c} {A : List (Nat × Option F'.Ask)} {p a b} {t t' : Tab c} (h : t'.filter (F'.nd ·.1) = t.filter (F'.nd ·.1)) (e : A.map (·.1) = u.asks.map (·.1) := by exact i.1)
    (z : u.disks = w.disks ++ [(p, a, t)] := by rfl) : Iv u ⟨X.K, X.view, A, X.disks ++ [(p, b, t')]⟩ := ⟨e, by simp only [z, map_append, i.2, map_cons, fl, h]⟩
theorem own_run {K held} : ∀ (st : Steps c), (∀ s ∈ st, ∃ f x, s = .own f x) → ∀ t, runSteps E w K held t st = (runSteps E w K held [] st).map (· ++ t)
  | [], _, _ => rfl
  | _ :: r, h, t => by
    obtain ⟨f, x, rfl⟩ := h _ (.head _); have := own_run (K := K) (held := held) r fun s m => h s (.tail _ m)
    rw [runSteps, runSteps, this (_ :: t), this [_]]
    simp [Option.map_bind, Function.comp_def]
theorem data_run {K held} : ∀ (st : Steps c), (∀ s ∈ st, ∃ f x, s = .own f x ∧ F'.nd f = false) → ∀ t, (∀ y ∈ t, F'.nd y.1 = false) →
    ∀ y ∈ (runSteps E w K held t st).getD [], F'.nd y.1 = false
  | [], _, _, h => h
  | _ :: r, h, t, k => by
    obtain ⟨f, x, rfl, n⟩ := h _ (.head _); have := data_run (K := K) (held := held) r (fun s m => h s (.tail _ m)) ((f, x) :: t) (forall_mem_cons.2 ⟨n, k⟩)
    cases e : runSteps E w K held t (.own f x :: r); exact nofun
    rw [runSteps] at e; nx e; nx e; nx e; rw [e] at this; exact this
theorem restrict_fl {t t' : Tab c} (h : t'.filter (F'.nd ·.1) = t.filter (F'.nd ·.1)) : ∀ fs, (∀ f ∈ fs, F'.nd f = true) → restrict t' fs = restrict t fs
  | [], _ => rfl
  | f :: r, k => by
    have : ∀ t : Tab c, look t f = look (t.filter (F'.nd ·.1)) f := fun t => by
      unfold look; rw [find?_filter]; congr 2; funext y; cases e : y.1 == f; simp; simp [eq_of_beq e, k f (.head _)]
    have i := restrict_fl h r fun f m => k f (.tail _ m); unfold restrict at i ⊢
    rw [mapM_cons, mapM_cons, i, this t, this t', h]
theorem mapM_congr' {α β} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl | x :: l, h => by rw [mapM_cons, mapM_cons, h x (.head _), mapM_congr' fun y m => h y (.tail _ m)]
variable (L : Law F') (i : Iv w X)
include L i
theorem w_join (r hon hos od) (k : (hos.all fun h => can E X.1 (c.docPart h)) = hos.all fun h => can E w.K (c.docPart h)) : Goal F' E w X (.join r hon hos od) := OR.guard (by rw [put_len.1]; erw [k]; rfl) fun _ => by
  have a : (fun i => ((put F' w X).plan? i).map (·.part)) = fun i => (w.plan? i).map (·.part) := funext fun i => by
    rw [put_plan]; cases w.plan? i <;> rfl
  refine .some ?_
  rw [a, put_plan]
  generalize hy : (w.plan? r >>= _ : Option (PlanRec c)) = y
  generalize hz : ((w.plan? r).map (reP F') >>= _ : Option (PlanRec (ls c F'))) = z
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
  have bk : ∀ z, y = some z → ∃ x, w.plan? r = some x ∧ z.outs = x.outs := fun z e => by
    rw [← hy] at e; obtain ⟨x, p, e⟩ := bind_some e; obtain ⟨_, _, e⟩ := bind_some e; obtain ⟨_, _, e⟩ := bind_some e; cases e
    exact ⟨x, p, (map_congr_left fun o _ => by cases o; rfl; exact congrArg some (L.co ..)).trans (map_id' _)⟩
  clear hy hz
  rw [show (y.map (reP F')).toList.flatMap (·.outs.zipIdx) = y.toList.flatMap (·.outs.zipIdx) by cases y <;> rfl]
  erw [put_names]
  generalize hv : foldl _ w _ = v
  obtain ⟨s, hs⟩ : ∃ s, v = { w with names := s } := hv ▸ fold_name ..
  rw [put_plan]
  refine po (by subst hs; exact i) ((fun (a : World (ls c F')) (b : World c) (e : a = put F' b X) => (by rw [e, put_note, put_name] : a.name (noteAt a (.chg r 0)).toList (some r) (some (.chg r 0)) =
    put F' (b.name (noteAt b (.chg r 0)).toList (some r) (some (.chg r 0))) X)) _ _ ?_) (by cases y <;> rfl) rfl (.set bk (by subst hs; rfl))
  rw [show (((v.plan? r).map (reP F')).toList.map fun x => (x.tip, x.req)) = (v.plan? r).toList.map fun x => (x.tip, x.req) by cases v.plan? r <;> rfl,
    show (y.map (reP F')).isNone = y.isNone by cases y <;> rfl]
  simp only [put, map_set]

theorem w_plan (p d tip q tape) (k : E.knows X.1 = E.knows w.K ∨ (Move.plan (c := c) p d tip q tape).input = .nil) : Goal F' E w X (.plan p d tip q tape) := OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
  have py : ∀ y ∈ q.outs.map (·.1) ++ [q.chg], payee E (put F' w X) y = payee E w y := fun y m => by
    cases y; rfl
    refine k.elim (fun k => congrArg (fun f : W → Bool => if f _ = true then _ else _) k) fun k => ?_
    have := filterMap_eq_nil_iff.1 (TwoOrders.list_inj (k.trans (rfl : Doc.nil = Doc.list []))) _ m; cases this
  rw [py _ (mem_append_right _ (.head _))]
  refine OR.img (r := id) ((mapM_congr' fun ⟨y, j⟩ m => congrArg (Option.map _) (py _ (mem_append_left _ (mem_map_of_mem (fst_mem_of_mem_zipIdx m))))).trans Option.map_id'.symm) fun outs _ => OR.same fun chg _ => ?_
  dsimp only [id]
  generalize hk : List.eraseDups (w.hkeys ++ _) = hks
  erw [hk, show noteAt (put F' { w with hkeys := hks } X) = noteAt { w with hkeys := hks } from funext put_note, put_len.1]
  generalize hi : mapM (m := Option) _ q.ins = ins
  erw [hi]
  rcases ins with _ | ins
  · exact .some (po i (by simp only [put, map_append]; rfl) rfl rfl .app)
  · dsimp only
    rw [L.dk (diskOf (c := ls c F') _ p d).1 (diskOf (c := c) { w with hkeys := hks } p d).1]
    generalize hz : c.part _ _ _ _ _ = z
    erw [hz]
    rcases z with _ | ⟨pl, pt, dk'⟩
    · exact .some (po i (by simp only [put, map_append]; rfl) rfl rfl .app)
    · refine .some ?_
      rw [show align (c := ls c F') (c.made pl 0).1 outs = align (c := c) (c.made pl 0).1 outs by krfl]
      erw [put_names (w := { w with hkeys := hks }) (X := X), put_name]
      generalize hv : foldl _ _ _ = v
      obtain ⟨s, rfl⟩ : ∃ s, v = { w with hkeys := hks, names := s } := hv ▸ fold_name ..
      exact po (i.save (disk_fl i p d)) (by simp only [put, map_append]; rfl) rfl rfl .app
theorem w_press (r to) : Goal F' E w X (.press r to) := OR.ite (by rw [put_len.1]; rfl) fun _ => .some (by
  rw [put_closed]
  generalize hx : (w.plan? r).filter (·.closed) = x; rcases x with _ | x
  · exact po i
  · dsimp only [Option.map_some]
    rw [show device (ls c F') E x.p (c.sreq x.plan x.p) = device c E x.p (c.sreq x.plan x.p) from rfl]
    generalize device c E x.p (c.sreq x.plan x.p) = y; rcases y with _ | ⟨D, ss⟩
    · exact po i
    · exact po i (by simp only [put, map_set]; rfl) rfl rfl (.set (z := some { x with txid := some D.txid, sigs := ss }) fun y e => ⟨x, (Option.filter_eq_some_iff.1 hx).1, by cases e; rfl⟩))
theorem w_prove (r d tip fee dp help) : Goal F' E w X (.prove r d tip fee dp help) := OR.img (put_node tip) fun n e =>
    OR.same fun an _ => OR.img (put_node an) fun na _ => OR.guard .rfl fun _ => by
  refine .some ?_
  generalize ha : (Option.filter _ (w.plan? r) >>= _ : Option (World c × PackRec c)) = a
  generalize hb : (Option.filter _ ((put F' w _).plan? r) >>= _ : Option (World (ls c F') × PackRec (ls c F'))) = b
  have : OR (fun x y => ∃ D, y = (put F' x.1 ⟨X.K, X.view, X.asks, D⟩, reK F' x.2) ∧ Iv x.1 ⟨X.K, X.view, X.asks, D⟩ ∧ x.1.plans = w.plans) a b := by
    subst ha hb
    refine OR.img (put_filter (F' := F') (w := w) (X := X) r (·.txid.isSome)) fun x _ => ?_
    refine OR.img (put_packs help) fun hs _ => ?_
    dsimp only; simp only [map_map, flatMap_map, put_run (k := none) (k' := none) rfl]
    rw [L.dk (diskOf (put F' w X) x.p d).1 (diskOf w x.p d).1]
    refine OR.same fun z q => ?_
    have o := own_run (E := E) (w := w) (K := none) (held := x.sigs ++ hs.flatMap fun k => (c.claims k.pack).2.filter w.log.contains) _ (L.pv _ _ _ _ _ _ _ _ _ z q)
    erw [o ((diskOf w x.p d).2 ++ _), o ((diskOf (put F' w X) x.p d).2 ++ _)]
    cases runSteps E w none _ [] z.2.1 with
    | none => exact .none
    | some tb =>
      have f : (tb ++ ((diskOf (put F' w X) x.p d).2 ++ hs.flatMap (·.tab))).filter (F'.nd ·.1) = (tb ++ ((diskOf w x.p d).2 ++ hs.flatMap (·.tab))).filter (F'.nd ·.1) := by
        simp only [filter_append]; erw [disk_fl i]
      exact OR.img (r := id) ((restrict_fl f _ (L.cl _)).trans Option.map_id'.symm) fun _ _ => .some ⟨_, by erw [put_name]; rfl, i.save f, rfl⟩
  rw [put_len.2.1]
  cases this with
  | none => exact po i (by simp only [put, map_append]; rfl)
  | some z => obtain ⟨_, rfl, z, y⟩ := z; exact po z (by simp only [put, map_append]; rfl) rfl rfl (.rf y)
theorem w_send (v to) : Goal F' E w X (.send v to) := by
  show OR _ (ite (v ≥ w.packs.length) _ _) (ite (v ≥ (put F' w X).packs.length) _ _)
  rw [put_len.2.1]; split; exact .none
  refine .some ?_
  generalize (if sees E to = true then [v] else []) = s
  erw [put_pack (w := { w with sent := s ++ w.sent }) (X := X)]
  generalize World.pack? (c := c) _ v = a
  unfold shown; rcases a with _ | k
  · exact po i
  · dsimp only [Option.map_some]; erw [put_owed (w := { w with sent := s ++ w.sent }) (X := X)]
    cases sees E to <;> exact po i
theorem w_block {tip b tab held packs hon} : Po E w X (addBlock E w tip b tab held packs hon) (addBlock E (put F' w X) tip b tab held packs hon) := by
  have ex : OR (fun z z' => z' = (reN F' z.1, z.2)) (extend E w tip b tab held) (extend E (put F' w X) tip b tab held) := OR.img (put_node tip) fun n _ =>
    OR.same fun ⟨st, fs, ss⟩ _ => OR.same fun tb _ => OR.guard (by unfold extOk; dsimp only; rw [map_map]; rfl) fun _ => .some (by
      simp only [put_planOf, put_len.2.2, reN, map_append, map_map, all_map]; rfl)
  have fm : ∀ {β} (f : PackRec (ls c F') → β), (packs.filterMap (put F' w X).pack?).map f = (packs.filterMap w.pack?).map (f ∘ reK F') := fun f => by
    rw [show (put F' w X).pack? = _ from funext put_pack, ← map_filterMap, map_map]
  have : OR (fun z z' => z' = (reN F' z.1, z.2)) (btry E w tip b tab held packs hon) (btry E (put F' w X) tip b tab held packs hon) := by
    unfold btry; simp only [flatMap_def]; rw [fm]
    show OR _ (ite (coinsOk (c := c) ?x _ = true) _ _) (ite (coinsOk (c := c) ?x _ = true) _ _)
    cases coinsOk (c := c) _ _; exact .none; exact ex
  rw [addBlock_eq, addBlock_eq]
  generalize btry E w _ _ _ _ _ _ = z at this; generalize btry E _ _ _ _ _ _ _ = z' at this
  cases this with
  | none =>
    exact po i rfl (by rw [put_node]; cases w.nodes[tip]? <;> rfl)
  | @some z z' r =>
    subst r
    have x : bxs (put F' w X) (reN F' z.1, z.2) = (bxs w z).map (reX F') := by simp only [bxs, put_len.2.2, filter_map]; rfl
    dsimp only [Option.map_some, Option.getD_some]; rw [x]
    generalize bxs w _ = xs
    have ml : bmail E (put F' w X) (xs.map (reX F')) = bmail E w xs := by simp only [bmail, flatMap_map, put_madeBy, put_len.2.2]; rfl
    have s : bw E (put F' w X) (xs.map (reX F')) = put F' (bw E w xs) X := by
      unfold bw bchg
      rw [put_chg, ml, ← put_nameS, ← put_name]
      simp only [flatMap_map, map_flatMap, map_map]; rfl
    rw [s, show (put F' (bw E w xs) X).names = (bw E w xs).names.map (reA F') from rfl]; generalize (bw E w xs).names = ns
    unfold bfin; rw [ml, put_len.2.2, map_map]
    erw [put_owed (w := { w with names := ns }) (X := X), ← map_filterMap, ← map_filterMap, fm]
    refine po i (by simp only [put, map_append]; rfl) ?_
    · rw [zip_map_left, map_map]
      refine congrArg (fun f => Ev.block _ _ _ _ (mergeSort (bpos _ (map f _)) fle) _ _) (funext fun y => ?_)
      show bform E (put F' { w with names := ns } X) _ b (reX F' y.1, y.2) = _
      simp only [bform, put_planOf, put_verOf, show nmS E (put _ _ _) = _ from funext put_nmS, put_nm] <;> rfl
theorem w_agg (a tip op args) : Goal F' E w X (.agg a tip op args) := OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => by
  refine .some ?_
  rw [put_len.2.1]; erw [show (put F' w X).taint = w.taint from rfl]
  generalize (if args.any w.taint.contains = true then [w.packs.length] else []) = tt
  generalize hx : (List.mapM _ args >>= _ : Option (PackRec c)) = x
  generalize hy : (List.mapM _ args >>= _ : Option (PackRec (ls c F'))) = y
  have : OR (fun x y => y = reK F' x) x y := by
    subst hx hy
    refine OR.img (put_packs (F' := F') (w := { w with taint := tt ++ w.taint }) (X := X) args) fun ks u => ?_
    extract_lets p1 j1 p2 j2
    have k : ∀ an, OR (fun x y => y = reK F' x) (j1 an) (j2 an) := fun an => by
      have e2 : p2 = p1 := by simp only [p1, p2, flatMap_map, map_map]; rfl
      clear_value p1 p2; subst e2
      simp only [j1, j2, map_map, flatMap_map, all_map, find?_map, Option.map_map, ← map_take, ← apply_ite (List.map (reK F'))]
      refine OR.same fun ⟨k, st⟩ z => OR.guard .rfl fun _ => ?_
      erw [put_run (F' := F') (w := { w with taint := tt ++ w.taint }) (X := X) rfl]
      exact OR.same fun _ _ => .some rfl
    clear_value j1 j2
    cases op
    · exact OR.same fun _ _ => k _
    all_goals (dsimp only; rw [head?_map, Option.map_map]; exact OR.same fun _ q => k _)
  cases this with
  | none => exact po i (by simp only [put, map_append]; rfl)
  | some z => subst z; exact po i (by simp only [put, map_append]; rfl)
theorem w_step {m} (k : E.knows X.1 = E.knows w.K ∨ m.input = .nil) (nd : ∀ p d, m ≠ .reveal (.disk p d)) : Goal F' E w X m := by
  have cn := fun n => can_of (k.resolve_right n)
  have rn := fun n held => put_run (F' := F') (w := w) (X := X) (k' := some X.1) (k := some w.K) (held := held) (congrArg some (cn n))
  have ak : ∀ s : Nat, OR (fun x y => y.1 = x.1) w.asks[s]? (put F' w X).asks[s]? := fun s => by
    have := congrArg (·[s]?) i.1; simp only [getElem?_map] at this; show OR _ _ X.asks[s]?
    generalize w.asks[s]? = x at this; generalize X.asks[s]? = y at this
    cases x <;> cases y <;> first | exact .none | exact .some (Option.some.inj this) | cases this
  cases m with
  | plan => exact w_plan L i _ _ _ _ _ k
  | join _ _ hos => exact w_join L i _ _ _ _ (by cases hos; rfl; rw [cn nofun])
  | press => exact w_press L i .. | prove => exact w_prove L i .. | send => exact w_send L i .. | agg => exact w_agg L i ..
  | nop => exact .some (po i)
  | part r => exact OR.ite rfl fun _ => .some (by rw [put_plan]; cases w.plan? r <;> exact po i)
  | pressX p s =>
    exact OR.guard (by erw [cn nofun]) fun _ => by
      rw [show device (ls c F') E p s = device c E p s from rfl]
      generalize device c E p s = y; rcases y with _ | ⟨D, ss⟩ <;> exact .some (po i)
  | job r tip _ _ to =>
    exact OR.img (put_node tip) fun n e => OR.same fun an _ => by
      rw [put_closed]; generalize (w.plan? r).filter (·.closed) = x
      cases x <;> cases sees E to <;> exact .some (po i)
  | ask a j d tip pol to =>
    refine OR.img (put_node tip) fun n e => OR.guard .rfl fun _ => ?_
    rw [put_note]; refine .some ?_
    rw [show credited (put F' w X) (reN F' n) a = credited w n a from rfl, show (put F' w X).asks.length = w.asks.length by simpa [put] using congrArg length i.1]
    cases h : (noteAt w j).filter (credited w n a) with
    | none => exact po (i.save (disk_fl i _ d) (by simp [put, World.save, i.1]))
    | some y =>
      obtain ⟨q, hq⟩ := L.ask (keys c E a.1) n.chain (a, y) pol (E.coin w.t)
      simp only [Option.bind_some, hq]
      exact po (i.save (disk_fl i _ d) (by simp [put, World.save, i.1])) rfl rfl ⟨_, y, q, (Option.filter_eq_some_iff.1 h).1, hq, rfl, rfl⟩
  | serve s d tip =>
    refine (ak s).bind fun ⟨p, q⟩ ⟨p', q'⟩ _ _ z => OR.img (put_node tip) fun n e => ?_
    cases z; dsimp only; rw [put_len.2.1]; simp only [put_run rfl]
    have no : ∀ {t : Tab c}, (∀ y ∈ t, F'.nd y.1 = false) → t.filter (F'.nd ·.1) = [] := fun h => filter_eq_nil_iff.2 fun y m => by simp [h y m]
    have db : ∀ {α β} {K} {l : List α} {f : α → List β} {g : β → _}, (l.flatMap fun q => (f q).filterMap fun y => ((runSteps E w K [] [] (c.store n.chain)).getD []).find? (g y)).filter (F'.nd ·.1) = [] :=
      no fun y m => by obtain ⟨_, _, m⟩ := mem_flatMap.1 m; obtain ⟨_, _, m⟩ := mem_filterMap.1 m; exact data_run _ (L.st _) [] nofun y (mem_of_find?_eq_some m)
    refine .some (po (i.save ?_) (by cases q <;> cases q' <;> simp only [L.sv, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.bind_none, put, World.save, map_append, map_cons, map_nil] <;> rfl))
    simp only [filter_append]; erw [db, db, disk_fl i, no (data_run _ ?_ [] nofun), no (data_run _ ?_ [] nofun)]
    · cases q; exact nofun; simp [L.sv]
    · cases q'; exact nofun; exact fun s m => L.st _ s (L.sub _ _ m)
  | answer a d tip =>
    exact OR.same fun s _ => OR.guard (by erw [cn nofun]) fun _ => (ak s).bind fun ⟨p, _⟩ ⟨p', _⟩ _ _ z => OR.img (put_node tip) fun n _ => by
      cases z; erw [rn nofun]; refine OR.same fun _ _ => .some (po (i.save ?_)); simp only [filter_append]; erw [disk_fl i]; rfl
  | mine tip vs =>
    exact OR.img (put_node tip) fun n e => OR.guard .rfl fun mx => by
      rw [put_packs]
      cases u : vs.mapM w.pack? with
      | none => exact .some (po i)
      | some ks =>
        dsimp only [Option.map_some]; simp only [map_map, flatMap_map]
        exact .some (w_block L i)
  | forge tip b st =>
    exact OR.guard (by erw [cn nofun]) fun _ => by erw [rn nofun]; exact OR.same fun _ _ => .some (w_block L i)
  | offer p st =>
    exact OR.guard (by erw [cn nofun]; rfl) fun _ => by
      erw [rn nofun]; exact OR.same fun _ _ => .some (po i (by simp only [put, map_append, length_map]; rfl) (by simp only [put_planOf, put_verOf, put_len.2.1]))
  | deliver a n tip => exact OR.guard (by rw [put_len.2.2]; erw [cn nofun]) fun _ => by erw [put_chg, put_name]; obtain ⟨_, e⟩ := chg_names w [sv n]; exact .some (po (by rw [e]; exact i) rfl (by rw [put_nm] <;> rfl) rfl (.rf (by rw [e]; rfl)))
  | credit a j d tip =>
    exact OR.img (put_node tip) fun n e => by
      rw [put_note]; dsimp only; rw [L.dk (diskOf (put F' w X) a.1 d).1 (diskOf w a.1 d).1]
      exact .some ((fun (b : Bool) z s e => by cases b <;> exact po (i.save (disk_fl i _ d)) : ∀ (b : Bool) z s e,
        Po E w X (((if b then { w with credits := z } else w).save a.1 s (diskOf w a.1 d).2).emit (.credit a j tip b) e)
          (((if b then { put F' w X with credits := z } else put F' w X).save a.1 s (diskOf (put F' w X) a.1 d).2).emit (.credit a j tip b) e)) _ _ _ _)
  | reveal x =>
    exact OR.ite rfl fun _ => by
      cases x with
      | disk => exact absurd rfl (nd _ _)
      | note j => exact .some (by rw [put_note]; exact po i)
      | plan r => refine .some ?_; rw [put_closed]; generalize (w.plan? r).filter (·.closed) = x; cases x <;> exact po i
      | _ => exact .some (po i)
end LedgerRules.Criterion.TwoOrders.WireForms.ListedAsks
