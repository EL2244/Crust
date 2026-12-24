import Gyre.Async.Proof.Keygen.CoverActs
import Gyre.Async.Quantum.Proof.Hashed.Open
open Gyre.Async.Coupling
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Near
open Filter Gyre.Async Gyre.Async.Ctx Gyre.Async.Coupling.Cover
open Gyre.Async.Base.Cover (Loc)
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {T : Type} {l : Filter T} {t₀ : T} {c : Ctx K A P} {o : T → Ctx K A P} {sup : Sid P A → List Shape → List Val}
  {D : T → Digs P A}

structure DigsLoc (l : Filter T) (t₀ : T) (D : T → Digs P A) : Prop where
  leaf : ∀ z n, Loc l t₀ fun t => (D t).leaf z n
  list : ∀ z, Loc l t₀ fun t => (D t).list z
  node : ∀ a b, Loc l t₀ fun t => (D t).node a b
  vec : ∀ s st j k e, Loc l t₀ fun t => (D t).vec s st j k e
namespace DigsLoc
variable (d : DigsLoc l t₀ D)
include d
theorem tree : ∀ n ds, Loc l t₀ fun t => Hashed.tree (D t) n ds
  | 0, _ => .const _
  | n + 1, ds => Loc.app (fun t (z : ℕ × ℕ) => (D t).node z.1 z.2)
      (Loc.comp₂ Prod.mk (tree n (ds.take (2 ^ n))) (tree n (ds.drop (2 ^ n)))) (d.node _ _)
theorem levels : ∀ n ds, Loc l t₀ fun t => Hashed.levels (D t) n ds
  | 0, _ => .const _
  | n + 1, ds => Cover.Loc.append (Cover.Loc.append (levels n _) (levels n _)) ((d.tree (n + 1) ds).comp ([·]))
theorem climb : ∀ ws v n, Loc l t₀ fun t => Hashed.climb (D t) v n ws
  | [], _, _ => .const _
  | w :: ws, v, n => Loc.app (fun t v' => Hashed.climb (D t) v' (n / 2) ws) (Loc.ite (d.node v w) (d.node w v)) (climb ws _ _)
theorem stub (lf) : Loc l t₀ fun t => Hashed.stub (D t) lf :=
  (d.list { lf with part := 0 }).comp fun n => ({ lf with b := Nat.pair lf.b n, frag := [] } : Leaf P A)
theorem stubDig (z) : Loc l t₀ fun t => Hashed.stubDig (D t) z := d.leaf _ _
theorem leafDig (lf) : Loc l t₀ fun t => Hashed.leafDig (D t) lf := Loc.app (fun t z => Hashed.stubDig (D t) z) (d.stub lf) (d.stubDig _)
theorem leaves (n) (lvs : List (Leaf P A)) : Loc l t₀ fun t => Hashed.tree (D t) n (lvs.map (Hashed.leafDig (D t))) :=
  Loc.app (fun t ds => Hashed.tree (D t) n ds) (Loc.map (L := lvs) d.leafDig) (d.tree _ _)
theorem rootOn (s b i j lvs) : Loc l t₀ fun t => Hashed.rootOn (D t) s b i j lvs := by
  have key : Loc l t₀ fun t => lvs.getLast?.elim 0 ((D t).leaf · 0) := by
    cases lvs.getLast? with
    | none => exact .const _
    | some z => exact d.leaf z 0
  exact (Loc.app (fun t (z : ℕ × ℕ) => (D t).node z.1 z.2) (Loc.comp₂ Prod.mk (d.leaves _ _) key) (d.node _ _)).comp (root s b i j)
theorem totalDigs (zs) : Loc l t₀ fun t => Hashed.totalDigs (D t) zs := Loc.map fun z => Loc.ite (.const _) (d.list z)
theorem leads (way s i H j z) : Loc l t₀ fun t => Hashed.leads (D t) way s i H j z :=
  (Loc.app (fun t v => Hashed.climb (D t) v (s.members.idxOf z.h) (way.leaf j z.h)) (d.stubDig z) (d.climb _ _ _)).comp fun v =>
    decide (j ∈ s.members ∧ j ≠ i ∧ z.h ∈ s.members) && decide (z.sid = s ∧ z.b.unpair.1 = H.b ∧ z.i = i ∧ z.l = j ∧ z.frag = []) &&
      decide ((way.leaf j z.h).length = Plan.lg s.m + 1 ∧ rootOf H j = root s H.b i j v)
theorem rooted (way s i H j) : Loc l t₀ fun t => Hashed.rooted (D t) (orc c (o t)) way s i H j :=
  (Loc.app (fun t v => Hashed.climb (D t) v (s.members.idxOf j) (way.path j)) (d.list (totLeaf s H.b i j (way.total j)))
    (d.climb _ _ _)).comp fun v => if c.itemVals s i H.prev H.N j = [] then decide (way.total j = List.replicate (s.f + 1) 0)
      else decide ((way.total j).length = s.f + 1 ∧ (way.path j).length = Plan.lg s.m ∧
        H.roots.getD s.n [] = root s H.b i (sumName c s i H.prev H.N) v)
variable (h : Reads l t₀ sup o) {s : Sid P A}
include h
omit d in
theorem totals {W : T → ℕ → A →ₗ[K] A} (hW : ∀ u, Loc l t₀ fun t => W t u) (i prev N keys sh) :
    Loc l t₀ fun t => Hashed.totals (orc c (o t)) (W t) s i prev N keys sh :=
  Loc.map fun j => Loc.ite (p := j = i ∨ c.itemVals s i prev N j = []) (.const _) ((total_loc c s prev hW fun v =>
    (h.mkItem (c := c) (s := s) i prev N keys sh j).comp fun it => c.itemAt s i prev N j it v).comp (totLeaf s (prev.length + 1) i j))
theorem header (i prev N keys sh) : Loc l t₀ fun t => Hashed.header (D t) (orc c (o t)) s i prev N keys sh := by
  let pt (t : T) (x : ℕ) (v : Val) : A := (orc c (o t)).dealPt s i prev N keys sh v x
  let positionRoots (t : T) : List (List (Leaf P A)) := s.positions.map fun j => if j ∈ s.members ∧ j ≠ i then
    Hashed.rootOn (D t) s (prev.length + 1) i j (c.mkRoot s i prev N j (keyOf keys j) ((orc c (o t)).mkItem s i prev N keys sh j)) else []
  let tots (t : T) (ro : List (List (Leaf P A))) : List (Leaf P A) := root s (prev.length + 1) i (sumName c s i prev N)
    (Hashed.tree (D t) (Plan.lg s.m) (Hashed.totalDigs (D t) (Hashed.totals (orc c (o t)) ((o t).colW s i prev N ro) s i prev N keys sh)))
  let ms (t : T) (roots : List (List (Leaf P A))) : List A :=
    (o t).masked s i prev N roots ((orc c (o t)).dealTot s i prev N keys sh)
  let hd (t : T) (ro roots : List (List (Leaf P A))) (m : List A) : Header P A :=
    ⟨prev, N, roots, m, ((List.range 3).map fun k => (List.range (s.f + 1)).map fun x =>
        ((o t).forms s i prev N roots m k).ev (pt t x)) ++
      [(List.range (s.f + 1)).map fun x => weighted ((o t).coefW s i prev N roots)
        (c.total ((o t).colW s i prev N ro) s prev (pt t x))]⟩
  have h1 : Loc l t₀ positionRoots := Loc.map fun j => Loc.ite (Loc.app (fun t it => Hashed.rootOn (D t) s (prev.length + 1) i j
    (c.mkRoot s i prev N j (keyOf keys j) it)) (h.mkItem i prev N keys sh j) (d.rootOn ..)) (.const _)
  have h2 (ro) : Loc l t₀ fun t => tots t ro := (Loc.app (fun t ds => Hashed.tree (D t) (Plan.lg s.m) ds)
    (Loc.app (fun t zs => Hashed.totalDigs (D t) zs) (totals h (fun u => h.colW s i prev N ro u) i prev N keys sh) (d.totalDigs _))
    (d.tree _ _)).comp _
  have h3 (r) : Loc l t₀ fun t => ms t r := by
    filter_upwards [(h.masked s i prev N r ((orc c (o t₀)).dealTot s i prev N keys sh)).ev,
      Loc.list (L := sup s prev) fun v _ => h.dealTot (c := c) i prev N keys sh v] with t e1 e2
    exact (h.maskedDealt t s i prev N r _ _ e2).trans e1
  have h4 (ro r m) : Loc l t₀ fun t => hd t ro r m :=
    Loc.comp₂ (fun a b => (⟨prev, N, r, m, a ++ [b]⟩ : Header P A))
      (Loc.map fun k => Loc.map fun x => h.ev i prev N r m k fun v => h.dealPt i prev N keys sh v x)
      (Loc.map fun x => Cover.Loc.weighted (fun g => h.coefW _ _ _ _ _ g)
        (total_loc c s prev (fun u => h.colW _ _ _ _ _ u) fun v => h.dealPt i prev N keys sh v x))
  have h5 (ro r) : Loc l t₀ fun t => hd t ro r (ms t r) := Loc.app (fun t m => hd t ro r m) (h3 r) (h4 ro r _)
  have h6 (ro) : Loc l t₀ fun t => hd t ro (ro ++ [tots t ro]) (ms t (ro ++ [tots t ro])) :=
    Loc.app (fun t tl => hd t ro (ro ++ [tl]) (ms t (ro ++ [tl]))) (h2 ro) (h5 ro _)
  exact Loc.app (fun t ro => hd t ro (ro ++ [tots t ro]) (ms t (ro ++ [tots t ro]))) h1 (h6 _)
variable (way : Way A)
omit d in
theorem scored (i H j k) : Loc l t₀ fun t => Hashed.scored (orc c (o t)) way s i H j k :=
  (Loc.comp₂ (· + ·) (h.score (c := c) i H (.const (way.total j))) (h.score (c := c) i H
    (h.total (c := c) i H fun v => h.strm s H.b i j k (.point v)))).comp fun a => decide (a = c.evalAt s.f (H.shown.getD 3 []) j)
theorem agree (i H j r k) : Loc l t₀ fun t => Hashed.agree (D t) (orc c (o t)) way s i H j r k :=
  Cover.Loc.and ((d.leaf (keyLeaf s H.b i j k) 0).comp fun v => decide ((way.leaf j r).getLast? = some v)) (scored h way i H j k)
theorem valid (i H j r lf) : Loc l t₀ fun t => Hashed.valid (D t) (orc c (o t)) way s i H j r lf :=
  Cover.Loc.and (Cover.Loc.and (Cover.Loc.and (Cover.Loc.and (.const _)
    (Loc.app (fun t z => Hashed.leads (D t) way s i H j z) (d.stub lf) (d.leads ..))) (.const (c.sliceOk s i H j lf.frag)))
    (d.rooted way s i H j)) ((Cover.Loc.weighCols (fun u => h.weighs (c := c) i H u) (.const lf.frag)).comp
      fun a => decide (a = evalCol (way.total j) r))
theorem pass (i H j key item) : Loc l t₀ fun t => Hashed.pass (D t) (orc c (o t)) way s i H j key item := by
  have polys : Loc l t₀ fun t => (List.range 3).all fun k => decide ((H.shown.getD k []).length = s.f + 1 ∧
      c.evalAt s.f (H.shown.getD k []) j =
        ((o t).forms s i H.prev H.N H.roots H.masked k).ev ((orc c (o t)).ptFrom s i H j key item)) :=
    Loc.all fun k => (h.ev i _ _ _ _ k (h.ptFrom i H j key item)).comp fun a =>
      decide ((H.shown.getD k []).length = s.f + 1 ∧ c.evalAt s.f (H.shown.getD k []) j = a)
  exact Cover.Loc.and (Cover.Loc.and (Cover.Loc.and (Cover.Loc.and (Cover.Loc.and
    (Cover.Loc.and (Cover.Loc.and ((h.total (c := c) i H (x := fun _ => c.itemAt s i H.prev H.N j item)
      fun _ => .const _).comp fun a => decide (way.total j = a ∧ (H.shown.getD 3 []).length = s.f + 1)) (d.rooted way s i H j))
    (scored h way i H j _)) (.of_all fun _ => rfl)) (.const _))
    ((d.rootOn s H.b i j (c.mkRoot s i H.prev H.N j key item)).comp fun r => decide (rootOf H j = r))) polys) (.const _)
omit way
variable (x : Proc P A) (au : P → Signed P A → Bool) (way : Way A)
theorem testHere (i H j lvs) : Loc l t₀ fun t => Hashed.testHere (D t) (orc c (o t)) x way s i H j lvs :=
  Cover.Loc.and (.const (c.onHeld .none x s H)) (d.agree h way i H j _ ((c.keyFrom s lvs).headD 0))
theorem helpFrom (b i H r j) : Loc l t₀ fun t => Hashed.helpFrom (D t) (orc c (o t)) x way s b i H r j :=
  Loc.bind (.const _) fun pay => by
    cases pay with
    | help _ _ k lf =>
      exact Loc.cond (Cover.Loc.and (d.valid h way i H j r lf) (d.agree h way i H j r k))
        ((colVals_loc c s H.prev fun v => h.strm s H.b i j k (.point v)).comp fun cs =>
          some (List.zipWith (· + ·) lf.frag (cs.map (evalCol · r)))) (.const _)
    | _ => exact .const _
theorem dealing (a) : Loc l t₀ fun t => Hashed.dealing (D t) (orc c (o t)) au x way a := by
  cases a with
  | deal s b keys N =>
    exact Loc.bind (.const (c.live x s)) fun y => Loc.bind (.const (c.prevFor .none x s b)) fun prev =>
      Loc.cond (.of_all fun _ => rfl) (Loc.res (Cover.Loc.append
        (Loc.comp₂ (fun H xs => [Fact.dealt s keys H, .first s y.1 H, .good s y.1 H [] [], .pts s y.1 H xs])
          (d.header (c := c) (s := s) h y.1 prev N keys y.2)
          (Loc.map (L := c.layout s prev) fun v => h.dealPt (c := c) (s := s) y.1 prev N keys y.2 v y.1))
        (Loc.map fun j => Loc.comp₂ (fun H it => Fact.made s j (.deal H (keyOf keys j) it))
          (d.header (c := c) (s := s) h y.1 prev N keys y.2) (h.mkItem (c := c) (s := s) y.1 prev N keys y.2 j)))) (.const _)
  | good s i H =>
    refine Loc.bind (.const (c.live x s)) fun y => Loc.bind (.const _) fun pay => ?_
    cases pay with
    | deal H' key item =>
      exact Loc.cond (Cover.Loc.and (.of_all fun _ => rfl) (d.pass h way i H y.1 key item)) (h.goodFacts i H y.1 key item).res (.const _)
    | _ => exact .const _
  | answer s b j =>
    refine Loc.bind (.const (c.live x s)) fun y => Loc.bind (.const _) fun z => Loc.bind (.const _) fun pay => ?_
    cases pay with
    | ask H' ls =>
      refine Loc.cond (.of_all fun _ => rfl) (Loc.res (Loc.comp (fun lvs => [toPosition s y.1 j (.answer b _ lvs)]) ?_)) (.const _)
      exact Loc.map fun k => (h.mkItem (c := c) (s := s) y.1 z.2.prev z.2.N z.1 y.2 k).comp
        fun it => c.mkLeaf s y.1 z.2.prev z.2.N k (keyOf z.1 k) it j
    | _ => exact .const _
  | forward s b i j =>
    refine Loc.bind (.const (c.live x s)) fun y => Loc.bind (.const _) fun H => Loc.bind (.const _) fun pay => ?_
    cases pay with
    | answer _ _ lvs => exact Loc.bind (Loc.ofilter (.const _) fun lf => d.valid h way i H j y.1 lf) fun _ => .const _
    | _ => exact .const _
  | rebuild s b i hs =>
    exact Loc.bind (.const (c.live x s)) fun y => Loc.bind (.const _) fun H => Loc.bind (.const _) fun q =>
      Loc.cond (Cover.Loc.and (Cover.Loc.and (.of_all fun _ => rfl) (Cover.Loc.and (.const _)
        (Loc.all fun lf => d.valid h way i H y.1 lf.h lf))) (.const _))
        (Loc.cond (d.testHere h x way i H y.1 _) (Loc.res (h.rebuilt i H y.1 _)) (Loc.res ((Loc.map d.stub).comp fun zs =>
          Fact.failed s b i q :: (s.members.filter fun k => decide (k ≠ i)).map fun k => toPosition s y.1 k (.complaint i b zs))))
        (.const _)
  | confirm s b i j =>
    exact Loc.bind (.const (c.live x s)) fun _ => Loc.bind (.const _) fun H => Loc.bind (.const _) fun _ =>
      Loc.bind (.const _) fun zs => Loc.cond (Cover.Loc.and (Cover.Loc.and (.of_all fun _ => rfl)
        (Cover.Loc.and (Cover.Loc.and (.const _) (Loc.all fun z => d.leads way s i H j z)) (d.rooted way s i H j)))
        ((d.testHere h x way i H j zs).comp not)) (.const _) (.const _)
  | relay s b i j hs =>
    exact Loc.bind (.const (c.live x s)) fun y => Loc.bind (.const _) fun H => Loc.bind (.const _) fun _ =>
      Loc.cond (Cover.Loc.and (Cover.Loc.and (.of_all fun _ => rfl)
          (Loc.all fun k => (d.helpFrom h x way b i H y.1 k).comp Option.isSome)) (.const _))
        (Loc.res <| Loc.comp (fun xs => [toPosition s y.1 j (.relay i b xs)]) (Loc.map (L := List.range (c.cols s H.prev).length)
          fun u => interp_loc c.I _ (fun k => (d.helpFrom (c := c) (s := s) h x way b i H y.1 k).comp
            fun a : Option (List A) => (a.getD []).getD u 0) j)) (.const _)
  | _ => exact .of_all fun _ => rfl
omit x au way in
theorem proof (ys pub st j cols ms w) (salts : List ℕ) : Loc l t₀ fun t =>
    let hs := s.positions.map fun k => (([] : List A), (D t).vec s st j k (vecFor cols ms k, salts.getD (k - 1) 0))
    let ts := (List.range (s.f + 1)).map fun g =>
      ms.getD g 0 + weighted ((o t).weight s pub.deals st j hs) (cols.map fun col => col.getD g 0)
    (⟨none, hs, ts, (o t).mulMasked s ys pub st j hs ts w⟩ : Proof P A) :=
  Loc.app (fun t (hs : List (List A × ℕ)) =>
      let ts := (List.range (s.f + 1)).map fun g =>
        ms.getD g 0 + weighted ((o t).weight s pub.deals st j hs) (cols.map fun col => col.getD g 0)
      (⟨none, hs, ts, (o t).mulMasked s ys pub st j hs ts w⟩ : Proof P A))
    (Loc.map fun k => (d.vec s st j k _).comp fun v => (([] : List A), v))
    (Loc.app (fun t (ω : ℕ → A) =>
        let ts := (List.range (s.f + 1)).map fun g => ms.getD g 0 + weighted ω (cols.map fun col => col.getD g 0)
        (⟨none, _, ts, (o t).mulMasked s ys pub st j _ ts w⟩ : Proof P A))
      (h.weight s pub.deals st j _) ((h.mulMasked s ys pub st j _ _ w).comp fun v => (⟨none, _, _, v⟩ : Proof P A)))
omit au way in
theorem mulSend (st salts) : Loc l t₀ fun t => Hashed.mulSend (D t) (orc c (o t)) x s st salts := by
  refine Loc.bind (.const (c.live x s)) fun y => Loc.bind (h.gate x st 2) fun pub => ?_
  let w := c.wires .none s pub (c.myPt x s); let ys := c.shapes .none s pub.deals
  have key := Loc.app (fun t xs => Reads.sendFacts c x s st salts y.1 pub xs
      (let cols := c.mulCols s ys st y.1 xs w; let ms := c.mulMasks s ys st y.1 w
        let hs := s.positions.map fun k => (([] : List A), (D t).vec s st y.1 k (vecFor cols ms k, salts.getD (k - 1) 0))
        let ts := (List.range (s.f + 1)).map fun g =>
          ms.getD g 0 + weighted ((o t).weight s pub.deals st y.1 hs) (cols.map fun col => col.getD g 0)
        (⟨none, hs, ts, (o t).mulMasked s ys pub st y.1 hs ts w⟩ : Proof P A)))
    (h.myVals (c := c) (s := s) x pub st) ((d.proof h ys pub st y.1 _ _ w salts).comp (Reads.sendFacts c x s st salts y.1 pub _))
  refine Loc.of_ev (key.ev.mono fun t e => ?_)
  have e1 (t) : (orc c (o t)).weight = (o t).weight := rfl
  have e2 (t) : (orc c (o t)).mulMasked = (o t).mulMasked := rfl
  simpa only [Reads.sendFacts, colsOn, masksOn, wires_orc, myPt_orc, shapes_orc, mulCols_orc, mulMasks_orc, w, ys, e1, e2] using e
omit au way in
theorem takeVec (st k ds m j) : Loc l t₀ fun t => Hashed.takeVec (D t) (orc c (o t)) x s st k ds m j := by
  refine Loc.bind (.const _) fun pay => ?_
  cases pay with
  | mulVec _ xs salt =>
    refine Loc.bind (.const _) fun pf => ?_
    filter_upwards [(h.weight s ds st j pf.hashes).ev, (d.vec s st j k (xs, salt)).ev] with t e e'
    have w (t) : (orc c (o t)).weight = (o t).weight := rfl
    simp only [w, e, e']
  | _ => exact .const _
omit au way in
theorem mulKing (st js m) : Loc l t₀ fun t => Hashed.mulKing (D t) (orc c (o t)) x s st js m :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (h.mulOn x st 2) fun pub =>
    Loc.bind (Loc.mapM fun j => (d.takeVec h x st y.1 pub.deals m j).comp (Option.map fun z => (j, z))) fun _ => .of_all fun _ => rfl
theorem act (F : Faults) (b) (hF : F = .none ∨ ∃ s, b = .join s) :
    Loc l t₀ fun t => Hashed.act (D t) (orc c (o t)) F au x way b := by
  rcases hF with rfl | ⟨s, rfl⟩
  · have k := h.act (c := c) x au b
    rcases b with a | a | _ | _ | _ | _ | _ | _
    · exact d.dealing h x au way a
    · cases a
      case mulSend s st salts => exact d.mulSend h x st salts
      case mulKing s st js m => exact d.mulKing h x st js m
      all_goals exact k
    all_goals exact k
  · exact h.actJoin x F
omit x au in
theorem step (a σ) : Loc l t₀ fun t => Hashed.step (D t) (orc c (o t)) way a σ := by
  have k := h.step (c := c) a σ
  cases a
  case loc pid b =>
    exact Loc.bind (.const (σ.running pid)) fun x => Loc.omap (d.act h x (c.auth σ) way .none b (.inl rfl)) fun _ => .const _
  all_goals exact k
end DigsLoc
theorem tested_orc (d : Ctx K A P) (x b) : tested (orc c d) x b = tested c x b := by
  rcases b with a | _ | _ | _ | _ | _ | _ | _
  · cases a <;> rfl
  all_goals rfl
theorem summed_orc (d : Ctx K A P) (x b) : summed (orc c d) x b = summed c x b := by
  unfold summed
  rw [tested_orc]
  rfl
theorem keyed_orc (d : Ctx K A P) (x b) : keyed (orc c d) x b = keyed c x b := by
  rcases b with a | _ | _ | _ | _ | _ | _ | _
  · cases a <;> rfl
  all_goals rfl
variable (h : Reads l t₀ sup o) (x : Proc P A)
include h
theorem DigsLoc.guard (d : DigsLoc l t₀ D) (way b) : Loc l t₀ fun t => Hashed.guard (orc c (o t)) x way (D t) b := by
  filter_upwards [Loc.list (L := tested c x b) fun z _ => d.valid (c := c) h way z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.h z.2.2.2.2 (s := z.1),
    Loc.list (L := stubs x b) fun z _ => d.leads way z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2,
    Loc.list (L := summed c x b) fun z _ => d.rooted (c := c) (o := o) way z.1 z.2.1 z.2.2.1 z.2.2.2,
    Loc.list (L := summed c x b) fun z _ => Loc.omap (.const (x.frame z.1 z.2.1 (1, none, z.2.2.1.b, 0))) fun pay =>
      h.total (c := c) (s := z.1) z.2.1 z.2.2.1 (x := fun _ => c.itemAt z.1 z.2.1 z.2.2.1.prev z.2.2.1.N z.2.2.2
        (match pay with | .deal _ _ item => item | _ => [])) fun _ => .const _] with t k1 k2 k3 k4
  simp only [Hashed.guard, tested_orc, summed_orc]
  refine propext (and_congr (forall₂_congr fun z hz => by rw [k1 z hz]) (and_congr (forall₂_congr fun z hz => by rw [k2 z hz])
    (and_congr (forall₂_congr fun z hz => by rw [k3 z hz]) (and_congr_right' ?_))))
  refine forall_congr' fun s => forall_congr' fun i => forall_congr' fun H => forall_congr' fun y => forall₃_congr fun _ _ _ =>
    forall_congr' fun hb => forall_congr' fun hy => forall_congr' fun hp => ?_
  have := k4 (s, i, H, y.1) (by simp [hb, summed, show c.live x s = some y from hy])
  simp only [hp, Option.map_some, Option.some.injEq] at this
  exact and_congr_right' (Eq.congr_right this)
theorem trees_loc (b) : Loc l t₀ fun t => trees (orc c (o t)) x b := by
  rcases b with a | _ | _ | _ | _ | _ | _ | _
  · cases a
    case deal s b keys N =>
      exact (Loc.bind (Loc.ofilter (.const (c.live x s)) fun _ => (h.actDeal (c := c) x b keys N).comp Option.isSome) fun y =>
        Loc.omap (.const (c.prevFor .none x s b)) fun prev => Loc.map fun j =>
          (h.mkItem (c := c) (s := s) y.1 prev N keys y.2 j).comp fun it =>
            (s, prev.length + 1, y.1, j, c.mkRoot s y.1 prev N j (keyOf keys j) it)).comp (·.getD [])
    all_goals exact .of_all fun _ => rfl
  all_goals exact .const _
theorem sums_loc (d : DigsLoc l t₀ D) (b) : Loc l t₀ fun t => sums (orc c (o t)) x (D t) b := by
  rcases b with a | _ | _ | _ | _ | _ | _ | _
  · cases a
    case deal s b keys N =>
      exact (Loc.bind (Loc.ofilter (.const (c.live x s)) fun _ => (h.actDeal (c := c) x b keys N).comp Option.isSome) fun y =>
        Loc.omap (.const (c.prevFor .none x s b)) fun prev => (Loc.app (fun t H => totals (orc c (o t))
          ((orc c (o t)).weighs s y.1 H) s y.1 prev N keys y.2) (d.header (c := c) h y.1 prev N keys y.2)
          (DigsLoc.totals h (fun u => h.weighs (c := c) y.1 _ u) ..)).comp
            fun zs => (s, prev.length + 1, y.1, sumName c s y.1 prev N, zs)).comp Option.toList
    all_goals exact .const _
  all_goals exact .const _
theorem vecs_loc (b) : Loc l t₀ fun t => vecs (orc c (o t)) x b := by
  rcases b with _ | a | _ | _ | _ | _ | _ | _
  · exact .const _
  · cases a
    case mulSend s st salts =>
      refine Loc.comp (fun z : Option (List _) => z.getD []) (Loc.bind (Loc.ofilter (.const (c.live x s)) fun _ =>
        (h.actMulSend (c := c) (s := s) x st salts).comp Option.isSome) fun y => Loc.omap (h.gate x st 2) fun pub => ?_)
      filter_upwards [(h.myVals (c := c) (s := s) x pub st).ev] with t e
      simp only [colsOn, masksOn, wires_orc, myPt_orc, shapes_orc, mulCols_orc, mulMasks_orc, e]
    all_goals exact .of_all fun _ => rfl
  all_goals exact .const _
end Gyre.Async.Hashed.Near
