import LedgerRules.TwoOrderDocuments
/-! One core under two orders: the parts that may read the order, worlds that agree, and the proof box on statements. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders
open List
macro "krfl" : tactic => `(tactic| set_option smartUnfolding false in rfl)
variable {W : Type}
/-- the parts of a core that may read the order of words -/
structure Alt (c : Core W) where
  apply : c.St → c.Blk → Option (c.St × List c.Fact × List (W × W))
  R : c.Fact → c.Wit → Option (List (W × W))
  accept : (Acct → c.PK) → c.Disk → List c.Blk → List (Acct × c.Note) → Acct × c.Note → Bool × c.Disk
  part : (Acct → c.PK) → c.Disk → List c.Blk → Req c.Note W → (Nat → W) → Option (c.Plan × c.Part × c.Disk)
  prove : (Acct → c.PK) → c.Disk → List c.Blk → c.Plan → List (W × W) → List c.Pack → Nat → Nat → (Nat → W) →
    Option (c.Pack × List (Step c.Fact c.Wit c.Op) × c.Disk)
  job : (Acct → c.PK) → List c.Blk → c.Plan → List (W × W) → Nat → Nat → Doc W × List (W × W)
  ask : (Acct → c.PK) → c.Disk → List c.Blk → Acct × c.Note → Pol → Option c.Ask → (Nat → W) → Option (c.Ask × c.Disk)
  store : List c.Blk → List (Step c.Fact c.Wit c.Op)
  agg : List c.Blk → AggOp → List c.Pack → (Nat → W) → Option (c.Pack × List (Step c.Fact c.Wit c.Op))
  mkBlk : List c.Blk → List c.Pack → c.Blk
@[reducible] def alt (c : Core W) (F : Alt c) : Core W :=
  { c with apply := F.apply, R := F.R, accept := F.accept, part := F.part, prove := F.prove, job := F.job, ask := F.ask,
           store := F.store, agg := F.agg, mkBlk := F.mkBlk }
@[reducible] def reE (E : Env W) (l : W → W → Bool) : Env W := { E with lt := l }
variable {c : Core W} {F : Alt c} (F' : Alt c)
@[reducible] def reX (x : Exec (alt c F)) : Exec (alt c F') := ⟨x.head, x.mv, x.node, x.epoch, x.planned⟩
@[reducible] def reN (n : Node (alt c F)) : Node (alt c F') := ⟨n.path, n.chain, n.st, n.exec.map (reX F'), n.clean⟩
@[reducible] def reP (x : PlanRec (alt c F)) : PlanRec (alt c F') :=
  ⟨x.p, x.tip, x.req, x.plan, x.part, x.outs, x.seeds, x.closed, x.alone, x.mixed, x.txid, x.sigs, x.id⟩
@[reducible] def reA (y : Name (alt c F)) : Name (alt c F') := ⟨y.nid, y.note, y.src, y.ref⟩
def reM : Move (alt c F) → Move (alt c F')
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a b | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
  | .send a b => .send a b | .agg a b d e => .agg a b d e | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d
  | .answer a b d e f => .answer a b d e f | .mine a b => .mine a b | .forge a b d => .forge a b d | .offer a b => .offer a b
  | .deliver a b d => .deliver a b d | .credit a b d e => .credit a b d e | .reveal x => .reveal x | .nop => .nop
/-- what may differ between the two worlds -/
structure Loose (c : Core W) where
  nodes : List (Node c)
  K : List W
  KF : Tab c
  view : List (Doc W)
  packs : List (Option (PackRec c))
  KC : List W
  disks : List (Nat × c.Disk × Tab c)
  inbox : List (Acct × c.Note × Nat)
  names : List (Name c)
variable {F'}
def put (w : World (alt c F)) (X : Loose (alt c F')) : World (alt c F') :=
  { t := w.t, nodes := X.nodes, log := w.log, presses := w.presses, K := X.K, KF := X.KF, KS := w.KS, view := X.view, ev := w.ev,
    plans := w.plans.map (·.map (reP F')), packs := X.packs, asks := w.asks, heard := w.heard, hkeys := w.hkeys, KC := X.KC,
    taint := w.taint, sent := w.sent, got := w.got, disks := X.disks, inbox := X.inbox, credits := w.credits, names := X.names,
    bad := w.bad, paks := w.paks, refused := w.refused }
variable [DecidableEq W] {w : World (alt c F)} {X : Loose (alt c F')} {E : Env W} {l : W → W → Bool}
theorem put_plan (r) : (put w X).plan? r = (w.plan? r).map (reP F') := by
  simp only [World.plan?, put, getElem?_map]; rcases w.plans[r]? with _ | _ | _ <;> rfl
theorem put_note (i) : noteAt (put w X) i = noteAt w i := by
  cases i <;> simp only [noteAt, put_plan]
  · cases w.plan? _ <;> rfl
  · cases w.plan? _ <;> rfl
  · rfl
theorem put_planOf (i) : planOf (put w X) i = planOf w i := by
  simp only [planOf, put, findIdx?_map]; congr 1; funext x; cases x <;> rfl
theorem put_planL : (put w X).planL = w.planL.map (Prod.map (reP F') id) := by
  simp only [World.planL, put, zipIdx_map, filterMap_map, map_filterMap]; congr 1; funext ⟨x, _⟩; cases x <;> rfl
theorem put_plansOf (i) : plansOf (put w X) i = (plansOf w i).map (Prod.map (reP F') id) := by
  simp only [plansOf, put_planL, filter_map]; rfl
theorem put_madeBy (h) : madeBy (put w X) h = madeBy w h := by simp only [madeBy, put_plansOf, flatMap_map]; rfl
theorem put_owed (ts) : owed (reE E l) (put w X) ts = owed E w ts := by simp only [owed, put_madeBy]; rfl
theorem put_nmS (h : X.names = w.names.map (reA F')) (s) : nmS (reE E l) (put w X) s = nmS E w s := by
  have a : ∀ i : Nat, ((put w X).names[i]?).bind (·.note) = (w.names[i]?).bind (·.note) ∧ ((put w X).names[i]?).bind (·.src) = (w.names[i]?).bind (·.src) ∧
      ((put w X).names[i]?).bind (·.ref) = (w.names[i]?).bind (·.ref) := fun i => by
    simp only [put, h, getElem?_map]; cases w.names[i]? <;> exact ⟨rfl, rfl, rfl⟩
  have b : ∀ p : Name (alt c F') → Bool, (put w X).names.findIdx p = w.names.findIdx (p ∘ reA F') := fun p => by simp only [put, h, findIdx_map]
  have b' : ∀ p : Name (alt c F') → Bool, (put w X).names.findIdx? p = w.names.findIdx? (p ∘ reA F') := fun p => by simp only [put, h, findIdx?_map]
  simp only [nmS, a, b, b']; krfl
theorem names_re (xs : List (Name (alt c F))) {w' : World (alt c F')} (h : w'.names = w.names.map (reA F')) :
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

/-! The proof box, read on statements. -/
section
variable {c : Core W} {w : World c}
abbrev fcts (t : Tab c) : List c.Fact := t.map (·.1)
def Valid (t : Tab c) : Prop := ∀ y ∈ t, (c.R y.1 y.2).isSome = true
theorem restrict_iff {t : Tab c} {fs} : (restrict t fs).isSome = true ↔ ∀ f ∈ fs, f ∈ fcts t := by
  refine ⟨fun h f m => ?_, fun h => ?_⟩
  · obtain ⟨tb, e⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨y, u, rfl⟩ := mem_map.1 (restrict_fst e ▸ m); exact mem_map_of_mem (restrict_sub e y u)
  · induction fs with
    | nil => rfl
    | cons f r ih =>
      obtain ⟨y, u, rfl⟩ := mem_map.1 (h f (.head _)); obtain ⟨x, e⟩ := look_of_mem u
      obtain ⟨tb, g⟩ := Option.isSome_iff_exists.1 (ih fun f m => h f (.tail _ m))
      unfold restrict at g ⊢; rw [mapM_cons, e, g]; rfl
theorem Valid.sub {t tb : Tab c} {fs} (v : Valid t) (e : restrict t fs = some tb) : Valid tb := fun y u => v y (restrict_sub e y u)
theorem Valid.app {t u : Tab c} (a : Valid t) (b : Valid u) : Valid (t ++ u) := all_app a b
theorem valid_of {G} (i : Inv E w G) {t : Tab c} (s : ∀ y ∈ t, y ∈ wits w) : Valid t := fun y u => let ⟨_, e, _⟩ := i.good y (s y u); e ▸ rfl
/-- the statement that a step enters, given the statements held -/
def stepF (E : Env W) (w : World c) (Kn : Option (List W)) (held : List (W × W)) (fs : List c.Fact) : Step c.Fact c.Wit c.Op → Option c.Fact
  | .own f x => if (Kn.all fun k => can E k (c.docWit x) && can E k (c.docFact f)) && (c.R f x).any (·.all (sigOk E w held)) then some f else none
  | .via op ps => if (Kn.all fun k => can E k (c.docOp op) && ps.all fun f => can E k (c.docFact f)) && ps.all fs.contains then c.postF op ps else none
theorem run_cons (law : PostLaw c) {Kn held} {t : Tab c} (v : Valid t) (s r) :
    (stepF E w Kn held (fcts t) s = none ∧ runSteps E w Kn held t (s :: r) = none) ∨ ∃ f x, stepF E w Kn held (fcts t) s = some f ∧
      Valid ((f, x) :: t) ∧ runSteps E w Kn held t (s :: r) = runSteps E w Kn held ((f, x) :: t) r := by
  cases s with
  | own f x =>
    rw [runSteps, stepF]
    cases Kn.all _ with
    | false => exact .inl ⟨rfl, rfl⟩
    | true => cases e : c.R f x with
      | none => exact .inl ⟨rfl, rfl⟩
      | some s => cases g : s.all (sigOk E w held) with
        | false => exact .inl ⟨by simp [g], by simp [g, guard]⟩
        | true => exact .inr ⟨f, x, by simp [g], forall_mem_cons.2 ⟨by rw [e]; rfl, v⟩, by simp [g, guard]⟩
  | via op ps =>
    rw [runSteps, stepF]
    cases Kn.all _ with
    | false => exact .inl ⟨rfl, rfl⟩
    | true =>
      have i := restrict_iff (t := t) (fs := ps)
      cases e : restrict t ps with
      | none =>
        rw [e] at i; unfold restrict at e
        have a : ps.all (fcts t).contains = false := Bool.eq_false_iff.2 fun h => nomatch i.2 fun f m => contains_iff_mem.1 (all_eq_true.1 h f m)
        exact .inl ⟨by rw [a]; rfl, by rw [e]; rfl⟩
      | some pr =>
        have a : ps.all (fcts t).contains = true := by simpa using i.1 (e ▸ rfl)
        have b := restrict_fst e; have d := v.sub e; unfold restrict at e
        rw [a, e]
        cases g : c.postF op ps with
        | none =>
          refine .inl ⟨rfl, ?_⟩
          show (c.post op pr >>= _) = none
          rcases c.post op pr with _ | ⟨f, x⟩; rfl
          show (c.R f x >>= _) = none
          cases c.R f x <;> rfl
        | some f =>
          obtain ⟨x, s, p, q, u⟩ := law op pr f d (b ▸ g)
          refine .inr ⟨f, x, rfl, forall_mem_cons.2 ⟨by rw [q]; rfl, v⟩, ?_⟩
          show (c.post op pr >>= _) = _
          rw [p]; show (c.R f x >>= _) = _
          have : s.all (pr.flatMap fun y => (c.R y.1 y.2).getD []).contains = true :=
            all_eq_true.2 fun y m => contains_iff_mem.2 (mem_flatMap.2 (u y m))
          rw [q]; simp [guard, this]
/-- steps whose result does not depend on the steps before them -/
theorem run_ind (law : PostLaw c) {Kn held} (g : Step c.Fact c.Wit c.Op → Option c.Fact) : ∀ {st} {t : Tab c}, Valid t →
    (∀ s ∈ st, ∀ fs, fcts t ⊆ fs → stepF E w Kn held fs s = g s) →
    (runSteps E w Kn held t st = none ∧ ∃ s ∈ st, g s = none) ∨ ∃ tb, runSteps E w Kn held t st = some tb ∧ Valid tb ∧
      (∀ s ∈ st, g s ≠ none) ∧ ∀ f, f ∈ fcts tb ↔ f ∈ fcts t ∨ ∃ s ∈ st, g s = some f
  | [], t, v, _ => .inr ⟨t, rfl, v, nofun, by simp⟩
  | s :: r, t, v, h => by
    have e := h s (.head _) _ (Subset.refl _)
    rcases run_cons (E := E) (w := w) (Kn := Kn) (held := held) law v s r with ⟨a, b⟩ | ⟨f, x, a, v', b⟩
    · exact .inl ⟨b, s, .head _, e ▸ a⟩
    · rw [b]; rw [e] at a
      rcases run_ind law g v' (fun s m fs u => h s (.tail _ m) fs fun y q => u (.tail _ q)) with ⟨p, s', m, q⟩ | ⟨tb, p, q, u, z⟩
      · exact .inl ⟨p, s', .tail _ m, q⟩
      · refine .inr ⟨tb, p, q, forall_mem_cons.2 ⟨by simp [a], u⟩, fun f' => (z f').trans ?_⟩
        simp only [fcts, map_cons, mem_cons, exists_eq_or_imp, a, Option.some.injEq, @eq_comm _ f f', or_assoc, or_left_comm]
end
/-- equal sets of statements -/
def FEq (t : Tab (alt c F)) (t' : Tab (alt c F')) : Prop := ∀ f : c.Fact, f ∈ fcts t ↔ f ∈ fcts t'
theorem FEq.app {a b : Tab (alt c F)} {a' b' : Tab (alt c F')} (x : FEq a a') (y : FEq b b') : FEq (a ++ b) (a' ++ b') := fun f => by
  simp only [fcts, map_append, mem_append]; exact or_congr (x f) (y f)
theorem restrictAlt {t : Tab (alt c F)} {t' : Tab (alt c F')} {fs fs'} (p : ∀ f, f ∈ fs ↔ f ∈ fs') (h : ∀ f ∈ fs, f ∈ fcts t ↔ f ∈ fcts t') :
    OR (fun a b => fcts a = fs ∧ fcts b = fs') (restrict t fs) (restrict t' fs') := .of
  (fun x e => let ⟨y, g⟩ := Option.isSome_iff_exists.1 (restrict_iff.2 fun f m => (h f ((p f).2 m)).1 (restrict_iff.1 (e ▸ rfl) f ((p f).2 m)))
    ⟨y, g, restrict_fst e, restrict_fst g⟩)
  fun y e => restrict_iff.2 fun f m => (h f m).2 (restrict_iff.1 (e ▸ rfl) f ((p f).1 m))
/-- the coalition's steps, written from words on which the relation is the same -/
theorem run2 (law : PostLaw (alt c F)) (law' : PostLaw (alt c F')) {k held}
    (hR : ∀ f x, can E k (c.docWit x) = true → can E k (c.docFact f) = true → F'.R f x = F.R f x) : ∀ (st) {t t'}, Valid t → Valid t' → FEq t t' →
    OR (fun a b => FEq a b ∧ Valid a ∧ Valid b) (runSteps E w (some k) held t st) (runSteps (reE E l) (put w X) (some k) held t' st)
  | [], _, _, v, v', e => .some ⟨e, v, v'⟩
  | s :: r, t, t', v, v', e => by
    have q : stepF (reE E l) (put w X) (some k) held (fcts t') s = stepF E w (some k) held (fcts t) s := by
      cases s with
      | own f x =>
        show ite ((can E k (c.docWit x) && can E k (c.docFact f) && (F'.R f x).any _) = true) _ _ = ite ((can E k (c.docWit x) && can E k (c.docFact f) && (F.R f x).any _) = true) _ _
        cases a : can E k (c.docWit x) with
        | false => rfl
        | true => cases b : can E k (c.docFact f) with
          | false => rfl
          | true => rw [hR f x a b]; rfl
      | via op ps =>
        have : (fcts t').contains = (fcts t).contains := funext fun f => Bool.eq_iff_iff.2 (by simp only [contains_iff_mem]; exact (e f).symm)
        simp only [stepF, this]; rfl
    rcases run_cons (E := E) (w := w) (Kn := some k) (held := held) law v s r with ⟨a, b⟩ | ⟨f, x, a, u, b⟩ <;>
      rcases run_cons (E := reE E l) (w := put w X) (Kn := some k) (held := held) law' v' s r with ⟨a', b'⟩ | ⟨f', x', a', u', b'⟩ <;>
      rw [b, b'] <;> cases a.symm.trans (q.symm.trans a')
    · exact .none
    · exact run2 law law' hR r u u' fun g => by simp only [fcts, map_cons, mem_cons]; exact or_congr .rfl (e g)
end LedgerRules.Criterion.TwoOrders
