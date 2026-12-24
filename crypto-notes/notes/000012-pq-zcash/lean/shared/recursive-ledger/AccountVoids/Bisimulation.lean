import LedgerRules.StandardPrivacy
import HostLayer.LossesCarryUp
import AccountVoids.DeviceAskSwap
import AccountVoids.AskTypeSwap
/-! Two designs whose plays show the same events and views share the privacy clauses. -/
namespace LedgerRules.SharedClauses
open LedgerRules.Criterion LedgerRules.PassiveSlot LedgerRules.Criterion.TwoOrders LedgerRules.Criterion.UnseenMerges List
variable {D' D D2 : Design} {a : List Acct} {C : List Role} {ok : Ords} {mde : Mode} {B G : List Ev → Bool} {L : Leak}
structure Pair (p : Play D' a C) (u : Play D a C) : Prop where
  lt : p.lt = u.lt
  x : p.x = u.x
  dk : p.ms.map Move.disk = u.ms.map Move.disk
  inp : p.ms.map Move.input = u.ms.map Move.input
  view : p.w.view = u.w.view
  good : ∀ mde B, p.good mde B = u.good mde B
  nxt : ∀ m, ∃ n : Move (D Term (symOps u.lt)), n.input = Move.input m ∧ (m.formed (symEnv a C p.lt) p.w = true → n.formed (symEnv a C u.lt) u.w = true) ∧
    (step (symEnv a C p.lt) p.w m).isSome = (step (symEnv a C u.lt) u.w n).isSome
variable {p : Play D' a C} {u : Play D a C}
theorem Pair.act (h : Pair p u) : p.act = u.act := by rw [Play.act, h.x, h.dk]; rfl
theorem Pair.seen (h : Pair p u) (k m) : p.seen k m = u.seen k m := by rw [Play.seen, h.inp, h.view, Play.seen]; congr 3; rw [h.lt]
theorem Pair.trans {v : Play D2 a C} (h : Pair p u) (k : Pair u v) : Pair p v := ⟨h.lt.trans k.lt, h.x.trans k.x, h.dk.trans k.dk, h.inp.trans k.inp, h.view.trans k.view,
  fun _ _ => (h.good ..).trans (k.good ..), fun m => let ⟨n, a, b, c⟩ := h.nxt m; let ⟨z, d, e, f⟩ := k.nxt n; ⟨z, d.trans a, e ∘ b, c.trans f⟩⟩
variable (D' D a C ok G) in
/-- G is read on the requests -/
def Like : Prop := (∀ p : Play D' a C, ok p.lt → G p.act.1 = true → ∃ u : Play D a C, Pair p u) ∧ ∀ u : Play D a C, ok u.lt → G u.act.1 = true → ∃ p : Play D' a C, Pair p u
theorem Like.trans (h : Like D' D a C ok G) (k : Like D D2 a C ok G) : Like D' D2 a C ok G :=
  ⟨fun p o g => let ⟨u, x⟩ := h.1 p o g; let ⟨v, y⟩ := k.1 u (x.lt ▸ o) (x.act ▸ g); ⟨v, x.trans y⟩,
   fun v o g => let ⟨u, y⟩ := k.2 v o g; let ⟨p, x⟩ := h.2 u (y.lt ▸ o) (y.act ▸ g); ⟨p, x.trans y⟩⟩
abbrev on (B G : List Ev → Bool) : List Ev → Bool := fun x => B x && G (x.map Ev.req)
section
variable (s : Like D' D a C ok G)
include s
theorem dn (o : ok p.lt) (g : p.good mde (on B G) = true) : ∃ u : Play D a C, Pair p u ∧ ok u.lt ∧ u.good mde B = true ∧ G u.act.1 = true :=
  have g := good_and.1 g; let ⟨u, h⟩ := s.1 p o g.2; ⟨u, h, h.lt ▸ o, h.good .. ▸ g.1, h.act ▸ g.2⟩
theorem up (o : ok u.lt) (g : u.good mde B = true) (k : G u.act.1 = true) : ∃ p : Play D' a C, Pair p u ∧ ok p.lt ∧ p.good mde (on B G) = true :=
  let ⟨p, h⟩ := s.2 u o k; ⟨p, h, h.lt ▸ o, good_and.2 ⟨h.good .. ▸ g, show G p.act.1 = true from h.act ▸ k⟩⟩
theorem priv (h : PrivAtO D ok mde B L a C) : PrivAtO D' ok mde (on B G) L a C := fun p q o o' g g' l => by
  obtain ⟨u, x, x1, x2, _⟩ := dn s o g; obtain ⟨v, y, y1, y2, y3⟩ := dn s o' g'
  have := h u v x1 y1 x2 y2 (x.x ▸ y.x ▸ l)
  refine ⟨fun e => ?_, fun m n w f f' e => ?_⟩
  · rw [x.seen, y.seen, x.lt, y.lt] at e
    obtain ⟨r, r1, r2, r3, r4, r5⟩ := this.1 e; obtain ⟨t, z, z1, z2⟩ := up s r1 r3 (r2 ▸ y3)
    exact ⟨t, z1, z.act.trans (r2.trans y.act.symm), z2, by rwa [x.x, z.x], by rwa [x.seen, z.seen, x.lt, z.lt]⟩
  · obtain ⟨m', a1, a2, a3⟩ := x.nxt m; obtain ⟨n', b1, b2, b3⟩ := y.nxt n
    rw [a3, b3]; rw [← a1, ← b1] at w e; rw [x.seen, y.seen] at e
    exact this.2 m' n' w (a2 f) (b2 f') (Eq.mp (congrArg₂ (OEq · · _ _) x.lt y.lt) e)
theorem fr {q : Play D' a C} {v : Play D a C} (x : Pair p u) (y : Pair q v) (k : G v.act.1 = true) (d) : FrO ok mde (on B G) L p q d ↔ FrO ok mde B L u v d :=
  ⟨fun ⟨r, r1, r2, r3, r4, r5, r6⟩ => let ⟨t, z, z1, z2, _⟩ := dn s r1 r3
    ⟨t, z1, z.act.symm.trans (r2.trans y.act), z2, by rwa [← z.x, ← y.x], by rwa [← x.seen, ← z.seen, ← x.lt, ← z.lt], z.seen .. ▸ r6⟩,
   fun ⟨r, r1, r2, r3, r4, r5, r6⟩ => let ⟨t, z, z1, z2⟩ := up s r1 r3 (r2 ▸ k)
    ⟨t, z1, z.act.trans (r2.trans y.act.symm), z2, by rwa [z.x, y.x], by rwa [x.seen, z.seen, x.lt, z.lt], (z.seen ..).trans r6⟩⟩
theorem count (h : CountAtO D ok mde B L a C) : CountAtO D' ok mde (on B G) L a C := fun p q o o' g g' l e => by
  obtain ⟨u, x, x1, x2, x3⟩ := dn s o g; obtain ⟨v, y, y1, y2, y3⟩ := dn s o' g'
  rw [x.seen, y.seen, x.lt, y.lt] at e
  simp only [fr s x x x3, fr s x y y3]; exact h u v x1 y1 x2 y2 (x.x ▸ y.x ▸ l) e
theorem whole (h : WholeAtO D ok mde B L a C) : WholeAtO D' ok mde (on B G) L a C := fun p q o o' g g' l n i j => by
  obtain ⟨u, x, x1, x2, _⟩ := dn s o g; obtain ⟨v, y, y1, y2, y3⟩ := dn s o' g'
  have nl : ∀ {p : Play D' a C} {u : Play D a C}, Pair p u → (∀ m ∈ p.ms, m.input = .nil) → ∀ m ∈ u.ms, m.input = .nil := fun a => by
    rw [← forall_mem_map (f := Move.input) (P := (· = .nil)), ← forall_mem_map (f := Move.input) (P := (· = .nil)), a.inp]; exact id
  obtain ⟨r, r1, r2, r3, r4⟩ := h u v x1 y1 x2 y2 (x.x ▸ y.x ▸ l) (by have := congrArg length x.dk; have := congrArg length y.dk; simp only [length_map] at *; omega) (nl x i) (nl y j)
  obtain ⟨t, z⟩ := s.2 r r1 (r2 ▸ y3)
  exact ⟨t, z.lt ▸ r1, z.act.trans (r2.trans y.act.symm), z.x.trans (r3.trans y.x.symm), by rwa [x.seen, z.seen, x.lt, z.lt]⟩
end
theorem lawQuad (s : Like D' D a C ends G) (h : QuadSorting.Law D mde B L a C) : QuadSorting.Law D' mde (on B G) L a C := ⟨priv s h.1, count s h.2⟩
theorem allQuad (s : Like D' D a C ends G) (h : QuadSorting.All D mde B L a C) : QuadSorting.All D' mde (on B G) L a C := ⟨lawQuad s h.1, whole s h.2⟩
theorem any_iff : (PrivAtO D (fun _ => True) mde B L a C ↔ PrivAt D mde B L a C) ∧ (CountAtO D (fun _ => True) mde B L a C ↔ CountAt D mde B L a C) ∧
    (WholeAtO D (fun _ => True) mde B L a C ↔ PoolPartsShown.WholeAt D mde B L a C) := by
  simp only [PrivAtO, PrivAt, CountAtO, CountAt, WholeAtO, PoolPartsShown.WholeAt, FrO, Fr, true_and, forall_const, and_self]
theorem law (s : Like D' D a C (fun _ => True) G) (h : LawAt D mde B L a C) : LawAt D' mde (on B G) L a C :=
  ⟨any_iff.1.1 (priv s (any_iff.1.2 h.1)), any_iff.2.1.1 (count s (any_iff.2.1.2 h.2))⟩
theorem all (s : Like D' D a C (fun _ => True) G) (h : Sort.AllAt D mde B L a C) : Sort.AllAt D' mde (on B G) L a C :=
  ⟨law s h.1, any_iff.2.2.1 (whole s (any_iff.2.2.2 h.2))⟩

/-- no hostile press, no stolen disk; asks (and their service) only if ak -/
def gE (ak : Bool) : Ev → Bool | .pressX _ | .reveal (.disk ..) => false | .ask .. | .absorb _ _ _ true => ak | _ => true
def gM {W} {c : Core W} (ak : Bool) : Move c → Bool | .pressX .. | .reveal (.disk ..) => false | .ask .. | .serve .. => ak | _ => true
def own (ak : Bool) (x : List Ev) : Bool := x.all (gE ak)
section
variable {W : Type} [DecidableEq W] {c c' : Core W} {E : Env W} {ak : Bool}
theorem tells {w : World c} {m e} (t : Tells E w m e) : gM ak m = gE ak e := by
  cases m <;> first | (cases t; rfl) | (obtain ⟨_, rfl⟩ := t; rfl) | (obtain ⟨_, _, _, _, rfl⟩ := t; rfl) | (obtain ⟨_, _, _, _, _, rfl⟩ := t; rfl) | (cases t; rename_i x; cases x <;> rfl)
theorem moves : ∀ (ms : List (Move c)) {w}, run E (World.start c) ms.reverse = some w → ms.map (gM ak) = (w.ev.map Ev.req).map (gE ak)
  | [], _, r => by cases r; rfl
  | m :: ms, v, r => by
    rw [TwoOrders.run_snoc] at r; obtain ⟨u, r, s⟩ := bind_some r
    obtain ⟨e, _, a, _, t⟩ := step_said s
    rw [a, map_cons, map_cons, map_cons, moves ms r, tells t]
variable (c c' E ak) in
structure Bis where
  dn : Move c' → Move c
  up : Move c → Move c'
  R : World c' → World c → Prop
  du : ∀ m, dn (up m) = m
  same : ∀ m, (dn m).input = m.input ∧ (dn m).disk = m.disk ∧ gM ak (dn m) = gM ak m ∧ kindM (dn m) = kindM m
  acct : acctOf c' E = acctOf c E
  start : R (World.start c') (World.start c)
  obs : ∀ {w v}, R w v → w.ev = v.ev ∧ w.view = v.view ∧ ∀ mde, fair mde w = fair mde v
  stp : ∀ {w v} m, R w v → gM ak m = true → OR R (step E w m) (step E v (dn m))
  some : ∀ {w v} m, R w v → (step E w m).isSome = (step E v (dn m)).isSome
  form : ∀ {w v} m, R w v → m.formed E w = (dn m).formed E v
theorem Bis.run (b : Bis c c' E ak) : ∀ (ms : List (Move c')) {w v}, b.R w v → (∀ m ∈ ms, gM ak m = true) → OR b.R (LedgerRules.run E w ms) (LedgerRules.run E v (ms.map b.dn))
  | [], _, _, h, _ => .some h
  | m :: r, _, _, h, g => by
    simp only [LedgerRules.run, map_cons, foldlM_cons]
    exact OR.bind (b.stp m h (g m (.head _))) fun _ _ _ _ k => b.run r k fun y n => g y (.tail _ n)
end
theorem play_own {ak} (p : Play D a C) (g : own ak p.act.1 = true) : ∀ m ∈ p.ms, gM ak m = true := by
  have := moves (ak := ak) p.ms.reverse (by rw [reverse_reverse]; exact p.ok)
  intro m n
  have k : gM ak m ∈ p.ms.reverse.map (gM ak) := mem_map_of_mem (mem_reverse.2 n)
  rw [this] at k; obtain ⟨e, i, q⟩ := mem_map.1 k
  exact q ▸ all_eq_true.1 g e (by simpa [Play.act, Play.x] using i)
theorem named_eq (p : Play D a C) : p.named = ((a.all fun x => a.all fun b => a.contains (x.1, b.2)) && p.ms.all fun m => kindM m != 0 ||
    m.input.words.all fun x => (acctOf (D Term (symOps p.lt)) (symEnv a C p.lt) x).isNone) := by
  unfold Play.named; congr 2; funext m; cases m <;> rfl
theorem like_of {ak} (h : ∀ lt, StrictTotal lt → ok lt → Nonempty (Bis (D Term (symOps lt)) (D' Term (symOps lt)) (symEnv a C lt) ak)) : Like D' D a C ok (own ak) := by
  have k : ∀ {lt t} (b : Bis (D Term (symOps lt)) (D' Term (symOps lt)) (symEnv a C lt) ak) {ms w r v s}, b.R w v →
      Pair (⟨lt, t, ms, w, r⟩ : Play D' a C) (⟨lt, t, ms.map b.dn, v, s⟩ : Play D a C) := fun b ms w r v s h => by
    have o := b.obs h
    refine ⟨rfl, congrArg reverse o.1, ?_, ?_, o.2.1, fun mde B => ?_, fun m => ⟨b.dn m, (b.same m).1, fun f => b.form m h ▸ f, b.some m h⟩⟩
    · rw [map_map]; exact map_congr_left fun m _ => (b.same m).2.1.symm
    · rw [map_map]; exact map_congr_left fun m _ => (b.same m).1.symm
    · simp only [Play.good, named_eq, taped, Play.x, o.1, o.2.2, all_map, Function.comp_def, b.same, b.acct]
  refine ⟨fun p o g => ?_, fun u o g => ?_⟩
  · obtain ⟨b⟩ := h _ p.ord o
    obtain ⟨v, s, z⟩ := (b.run p.ms b.start (play_own p g)).left p.ok
    exact ⟨_, k (s := s) (r := p.ok) b z⟩
  · have g := play_own u g; obtain ⟨lt, t, ms, v, s⟩ := u; obtain ⟨b⟩ := h lt t o
    have e : (ms.map b.up).map b.dn = ms := map_map.trans ((map_congr_left fun m _ => b.du m).trans (map_id' _))
    have := b.run (ms.map b.up) b.start (forall_mem_map.2 fun m n => by rw [← (b.same _).2.2.1, b.du]; exact g m n)
    generalize ms.map b.up = l at e this; subst e
    erw [s] at this; generalize r : LedgerRules.run _ _ l = x at this
    cases this with | some z => exact ⟨_, k (r := r) b z⟩
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {ak : Bool}
open LedgerRules.HostCore in
/-- a lawful disk -/
def bisD {Y : Cached c} {priv I} (L : Y.Law priv I) : Bis c Y.core E ak :=
  have ds : ∀ st, docSteps (c := c) st = docSteps (c := Y.core) st := fun st => congrArg Doc.list (map_congr_left fun s _ => by cases s <;> rfl)
  have st := fun {w : World Y.core} m (h : HostCore.Ok priv I E w) (t : theft m = false) => step_sim (X := w.view) L h m fun _ => t
  have sm : ∀ {w : World Y.core} m, HostCore.Ok priv I E w → (step E w m).isSome = (step E (HostCore.put w w.view) (HostCore.reM m)).isSome := fun {w} m h => by
    cases t : theft m with
    | false => exact (st m h t).isSome.symm
    | true => match m, t with | .reveal (.disk p d), _ => show (ite _ _ _ : Option _).isSome = (ite _ _ _ : Option _).isSome; split <;> rfl
  { dn := HostCore.reM, up := upM, R w v := HostCore.Ok priv I E w ∧ v = HostCore.put w w.view, du := re_up, acct := rfl, start := ⟨.start, rfl⟩
    same m := by cases m with | reveal x => cases x <;> exact ⟨rfl, rfl, rfl, rfl⟩ | _ => refine ⟨?_, rfl, rfl, rfl⟩; first | rfl | (show Doc.tup _ _ = Doc.tup _ _; rw [ds])
    obs := fun ⟨_, e⟩ => e ▸ ⟨rfl, rfl, fun _ => (HostCore.fair_put _).symm⟩
    stp := fun m ⟨h, e⟩ g => by
      have t : theft m = false := by cases m <;> first | rfl | (rename_i x; cases x <;> first | rfl | cases g)
      exact e ▸ (st m h t).imp fun _ _ s _ ⟨_, _, q, z, y⟩ => ⟨HostCore.step_ok L h s, by rw [q, z, y t]⟩
    some := fun m ⟨h, e⟩ => e ▸ sm m h
    form := fun m ⟨h, e⟩ => by subst e; cases m <;> first | exact sm _ h | (simp only [Move.formed, HostCore.reM, HostCore.put_len]; try rfl) }
def up2 {Y : OtherDevice.Swap c} : Move c → Move Y.core
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a b | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
  | .send a b => .send a b | .agg a b d e => .agg a b d e | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d
  | .answer a b d e f => .answer a b d e f | .mine a b => .mine a b | .forge a b d => .forge a b d | .offer a b => .offer a b
  | .deliver a b d => .deliver a b d | .credit a b d e => .credit a b d e | .reveal x => .reveal x | .nop => .nop
open LedgerRules.OtherDevice in
/-- another device, and another ask unless ak -/
def bisS {Y : Swap c} {Gd} (L : Y.Law E Gd) (k : ak = true → Y.ak = c.ask) : Bis c Y.core E ak :=
  have ds : ∀ st, docSteps (c := c) st = docSteps (c := Y.core) st := fun st => congrArg Doc.list (map_congr_left fun s _ => by cases s <;> rfl)
  have sm : ∀ {w : World Y.core} m, Gd (put w w.view) → (step E w m).isSome = (step E (put w w.view) (OtherDevice.reM m)).isSome := fun {w} m h => by
    cases m with
    | pressX p s => refine (OR.isSome (R := fun _ _ => True) (OR.guard .rfl fun _ => ?_)).symm; cases device Y.core E p s <;> cases device c E p s <;> exact .some trivial
    | ask _ _ _ tip => refine (OR.isSome (R := fun _ _ => True) (OR.img (OtherDevice.put_node tip) fun _ _ => OR.guard .rfl fun _ => ?_)).symm; exact .some trivial
    | _ => exact (step_sim L ⟨_, h⟩ _ trivial).isSome.symm
  { dn := OtherDevice.reM, up := up2, R w v := Gd v ∧ v = put w w.view, du m := by cases m <;> rfl
    acct := rfl, start := ⟨L.start, rfl⟩
    same m := by cases m with | reveal x => cases x <;> exact ⟨rfl, rfl, rfl, rfl⟩ | _ => refine ⟨?_, rfl, rfl, rfl⟩; first | rfl | (show Doc.tup _ _ = Doc.tup _ _; rw [ds])
    obs := fun ⟨_, e⟩ => e ▸ ⟨rfl, rfl, fun _ => (OtherDevice.fair_put _).symm⟩
    stp := fun m ⟨h, e⟩ g => by
      subst e
      exact (step_sim L ⟨_, h⟩ m (by cases m <;> first | trivial | exact k g | cases g)).imp fun _ _ _ s ⟨_, q, z⟩ => ⟨L.step h s, by rw [q, z]⟩
    some := fun m ⟨h, e⟩ => by subst e; exact sm m h
    form := fun m ⟨h, e⟩ => by subst e; cases m <;> first | exact sm _ h | (simp only [Move.formed, OtherDevice.reM, OtherDevice.put_len]; try rfl) }
def up3 {Y : OtherAskType.Swap c} : Move c → Move Y.core
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a b | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
  | .send a b => .send a b | .agg a b d e => .agg a b d e | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d
  | .answer a b d e f => .answer a b d e f | .mine a b => .mine a b | .forge a b d => .forge a b d | .offer a b => .offer a b
  | .deliver a b d => .deliver a b d | .credit a b d e => .credit a b d e | .reveal x => .reveal x | .nop => .nop
open LedgerRules.OtherAskType in
/-- another type of ask -/
def bisA {Y : Swap c} {Gd} (L : Y.Law E Gd) : Bis c Y.core E false :=
  have ds : ∀ st, docSteps (c := c) st = docSteps (c := Y.core) st := fun st => congrArg Doc.list (map_congr_left fun s _ => by cases s <;> rfl)
  have sm : ∀ {w : World Y.core} m, Gd (put w w.view) → (step E w m).isSome = (step E (put w w.view) (OtherAskType.reM m)).isSome := fun {w} m h => by
    cases m with
    | pressX p s => refine (OR.isSome (R := fun _ _ => True) (OR.guard .rfl fun _ => ?_)).symm; cases device Y.core E p s <;> cases device c E p s <;> exact .some trivial
    | ask _ _ _ tip => refine (OR.isSome (R := fun _ _ => True) (OR.img (OtherAskType.put_node tip) fun _ _ => OR.guard .rfl fun _ => ?_)).symm; exact .some trivial
    | serve _ _ tip => refine (OR.isSome (R := fun _ _ => True) (OR.img getElem?_map fun _ _ => OR.img (OtherAskType.put_node tip) fun _ _ => ?_)).symm; exact .some trivial
    | _ => exact (step_sim L ⟨_, h⟩ _ trivial).isSome.symm
  { dn := OtherAskType.reM, up := up3, R w v := Gd v ∧ v = put w w.view, du m := by cases m <;> rfl
    acct := rfl, start := ⟨L.start, rfl⟩
    same m := by cases m with | reveal x => cases x <;> exact ⟨rfl, rfl, rfl, rfl⟩ | _ => refine ⟨?_, rfl, rfl, rfl⟩; first | rfl | (show Doc.tup _ _ = Doc.tup _ _; rw [ds])
    obs := fun ⟨_, e⟩ => e ▸ ⟨rfl, rfl, fun _ => (OtherAskType.fair_put _).symm⟩
    stp := fun m ⟨h, e⟩ g => by
      subst e
      exact (step_sim L ⟨_, h⟩ m (by cases m <;> first | trivial | cases g)).imp fun _ _ _ s ⟨_, q, z⟩ => ⟨L.step h s, by rw [q, z]⟩
    some := fun m ⟨h, e⟩ => by subst e; exact sm m h
    form := fun m ⟨h, e⟩ => by subst e; cases m <;> first | exact sm _ h | (simp only [Move.formed, OtherAskType.reM, OtherAskType.put_len]; try rfl) }
def bisE {c' : Core W} (e : c' = c) : Bis c c' E ak := by
  subst e; exact ⟨id, id, Eq, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun e => e ▸ ⟨rfl, rfl, fun _ => rfl⟩,
    fun {w _} m e _ => by subst e; show OR _ _ (step E w m); cases step E w m; exact .none; exact .some rfl, fun _ e => e ▸ rfl, fun _ e => e ▸ rfl⟩
end
end LedgerRules.SharedClauses
