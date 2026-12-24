import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Signing.CoverLoc
import Gyre.Async.Statement.Model.Knowledge
set_option linter.unusedSectionVars false
namespace Gyre.Async.Coupling.Cover
open Filter Gyre.Async Gyre.Async.Ctx Gyre.Async.Base.Cover
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def orc (c d : Ctx K A P) : Ctx K A P :=
  { c with
    strm := d.strm, colW := d.colW, coefW := d.coefW, masked := d.masked, forms := d.forms, digestW := d.digestW
    chkMasked := d.chkMasked
    chkForms := d.chkForms, weight := d.weight, mulMasked := d.mulMasked, mulForms := d.mulForms, pad := d.pad
    circ := { c.circ with
      forms := d.circ.forms, prods := d.circ.prods, runs := d.circ.runs, live := d.circ.live
      accepts := d.circ.accepts, result := d.circ.result, omega := d.circ.omega, tee := d.circ.tee, bits := d.circ.bits } }

structure Reads {T : Type} (l : Filter T) (t₀ : T) (sup : Sid P A → List Shape → List Val) (o : T → Ctx K A P) : Prop where
  strm : ∀ s b i h κ u, Loc l t₀ fun t => (o t).strm s b i h κ u
  colW : ∀ s i prev N ro u, Loc l t₀ fun t => (o t).colW s i prev N ro u
  coefW : ∀ s i prev N ro g, Loc l t₀ fun t => (o t).coefW s i prev N ro g
  masked : ∀ s i prev N ro x, Loc l t₀ fun t => (o t).masked s i prev N ro x
  forms : ∀ s i prev N ro ms e, Loc l t₀ fun t => (o t).forms s i prev N ro ms e
  digestW : ∀ dg, Loc l t₀ fun t => (o t).digestW dg
  chkMasked : ∀ s η pub st j dg u x, Loc l t₀ fun t => (o t).chkMasked s η pub st j dg u x
  chkForms : ∀ s η pub st j pf e, Loc l t₀ fun t => (o t).chkForms s η pub st j pf e
  mulForms : ∀ s ys pub st j pf e, Loc l t₀ fun t => (o t).mulForms s ys pub st j pf e
  weight : ∀ s ds st j hs, Loc l t₀ fun t => (o t).weight s ds st j hs
  mulMasked : ∀ s ys pub st j hs ts x, Loc l t₀ fun t => (o t).mulMasked s ys pub st j hs ts x
  cforms : ∀ s η m vals st, Loc l t₀ fun t => (o t).circ.forms s η m vals st
  prods : ∀ s η vals k, Loc l t₀ fun t => (o t).circ.prods s η vals k
  runs : ∀ s η vals st, Loc l t₀ fun t => (o t).circ.runs s η vals st
  live : ∀ s η vals r, Loc l t₀ fun t => (o t).circ.live s η vals r
  accepts : ∀ s η vals r, Loc l t₀ fun t => (o t).circ.accepts s η vals r
  result : ∀ s η m vals r, Loc l t₀ fun t => (o t).circ.result s η m vals r
  pad : ∀ q s j r k, Loc l t₀ fun t => (o t).pad q s j r k
  omega : Loc l t₀ fun t => (o t).circ.omega
  tee : ∀ xs, Loc l t₀ fun t => (o t).circ.tee xs
  bits : ∀ s η vals k j, Loc l t₀ fun t => (o t).circ.bits s η vals k j
  maskedDealt : ∀ t s i prev N ro (x y : Val → A), (∀ v ∈ sup s prev, x v = y v) →
    (o t).masked s i prev N ro x = (o t).masked s i prev N ro y
  formsDealt : ∀ s i prev N ro ms e (x y : Val → A), (∀ v ∈ sup s prev, x v = y v) →
    ((o t₀).forms s i prev N ro ms e).lin x = ((o t₀).forms s i prev N ro ms e).lin y

variable {T α β : Type} {l : Filter T} {t₀ : T} {c : Ctx K A P} {o : T → Ctx K A P} {sup : Sid P A → List Shape → List Val}

theorem interp_loc (I : Nodes K) (js : List ℕ) {g : T → ℕ → A} (h : ∀ j, Loc l t₀ fun t => g t j) (x : ℕ) :
    Loc l t₀ fun t => I.interp js (g t) x := by
  filter_upwards [Loc.list (L := js) fun j _ => h j] with t e
  rw [interp_congr I e]
theorem Loc.any {f : T → α → Bool} {L : List α} (h : ∀ a, Loc l t₀ fun t => f t a) : Loc l t₀ fun t => L.any (f t) := by
  simpa only [List.any_map, Function.comp_def, id] using (Loc.map (L := L) h).comp fun x => x.any id
theorem Loc.flatMap {f : T → α → List β} {L : List α} (h : ∀ a, Loc l t₀ fun t => f t a) :
    Loc l t₀ fun t => L.flatMap (f t) := (Loc.map (L := L) h).comp List.flatten
theorem Loc.and {a b : T → Bool} (ha : Loc l t₀ a) (hb : Loc l t₀ b) : Loc l t₀ fun t => a t && b t :=
  Loc.comp₂ (· && ·) ha hb
theorem Loc.append {a b : T → List α} (ha : Loc l t₀ a) (hb : Loc l t₀ b) : Loc l t₀ fun t => a t ++ b t :=
  Loc.comp₂ (· ++ ·) ha hb

theorem wires_loc (c : Ctx K A P) (s : Sid P A) (pub : Pub P A) {pt : T → ℕ → Header P A → Val → A}
    (h : ∀ i H v, Loc l t₀ fun t => pt t i H v) : Loc l t₀ fun t => c.wires .none s pub (pt t) := by
  have e : ∀ᶠ t in l, ∀ b ∈ List.range (countedAll .none s pub.deals).length, ∀ d ∈ (countedAll .none s pub.deals).getD b [],
      ∀ v ∈ c.layout s ((c.shapes .none s pub.deals).take b), pt t d.1 d.2 v = pt t₀ d.1 d.2 v := by
    refine (eventually_all_finite (List.finite_toSet _)).2 fun b _ => ?_
    refine (eventually_all_finite (List.finite_toSet _)).2 fun d _ => ?_
    exact Loc.list fun v _ => h _ _ _
  filter_upwards [e] with t e
  refine Values.wire_congr fun b d hd v hv => e b (List.mem_range.2 ?_) d hd v hv
  by_contra hb
  rw [List.getD_eq_default _ _ (by omega)] at hd
  cases hd

theorem wires_orc (c d : Ctx K A P) (s : Sid P A) (pub : Pub P A) (pt) :
    (orc c d).wires .none s pub pt = c.wires .none s pub pt := by
  funext w
  cases w <;> simp only [Ctx.wires, Ctx.wire] <;> rfl
theorem wires_loc' (c : Ctx K A P) (o : T → Ctx K A P) (s : Sid P A) (pub : Pub P A) {pt : T → ℕ → Header P A → Val → A}
    (h : ∀ i H v, Loc l t₀ fun t => pt t i H v) : Loc l t₀ fun t => (orc c (o t)).wires .none s pub (pt t) := by
  simpa only [wires_orc] using wires_loc c s pub h

theorem Loc.weighted {w : T → ℕ → A} (hw : ∀ k, Loc l t₀ fun t => w t k) {xs : T → List A} (hx : Loc l t₀ xs) :
    Loc l t₀ fun t => Async.weighted (w t) (xs t) :=
  Loc.app (fun t ys => Async.weighted (w t) ys) hx
    ((Loc.map (L := (xs t₀).zipIdx) fun y => (hw y.2).comp fun a => a * y.1).comp List.sum)
theorem Loc.weighCols {W : T → ℕ → A →ₗ[K] A} (hW : ∀ u, Loc l t₀ fun t => W t u) {xs : T → List A}
    (hx : Loc l t₀ xs) : Loc l t₀ fun t => Ctx.weighCols (W t) (xs t) :=
  Loc.app (fun t ys => Ctx.weighCols (W t) ys) hx
    ((Loc.map (L := (xs t₀).zipIdx) fun y => (hW y.2).comp fun (f : A →ₗ[K] A) => f y.1).comp List.sum)
theorem colVals_loc (c : Ctx K A P) (s : Sid P A) (prev : List Shape) {x : T → Val → A}
    (hx : ∀ v, Loc l t₀ fun t => x t v) : Loc l t₀ fun t => c.colVals s prev (x t) :=
  Loc.map fun col => Loc.map fun v => by cases v with
    | none => exact .const _
    | some v => exact hx v
theorem total_loc (c : Ctx K A P) (s : Sid P A) (prev : List Shape) {W : T → ℕ → A →ₗ[K] A}
    (hW : ∀ u, Loc l t₀ fun t => W t u) {x : T → Val → A} (hx : ∀ v, Loc l t₀ fun t => x t v) :
    Loc l t₀ fun t => c.total (W t) s prev (x t) :=
  Loc.map fun g => Loc.weighCols hW ((colVals_loc c s prev hx).comp fun cs => cs.map (·.getD g 0))

namespace Reads
variable (h : Reads l t₀ sup o) {s : Sid P A}
include h

theorem ev (i prev N ro ms e) {x : T → Val → A} (hx : ∀ v, Loc l t₀ fun t => x t v) :
    Loc l t₀ fun t => ((o t).forms s i prev N ro ms e).ev (x t) := by
  filter_upwards [(h.forms s i prev N ro ms e).ev, Loc.list (L := sup s prev) fun v _ => hx v] with t e1 e2
  rw [e1, Form.ev, Form.ev, h.formsDealt s i prev N ro ms e _ _ e2]
theorem strPt (i prev keys v j) : Loc l t₀ fun t => (orc c (o t)).strPt s i prev keys v j := h.strm _ _ _ _ _ _
theorem freePt (i prev N keys v x) : Loc l t₀ fun t => (orc c (o t)).freePt s i prev N keys v x :=
  interp_loc c.I _ (h.strPt i prev keys v) x
theorem dealTot (i prev N keys sh v) : Loc l t₀ fun t => (orc c (o t)).dealTot s i prev N keys sh v := by
  cases v with
  | share k => exact .const _
  | opn k => exact .const _
  | a r => exact h.freePt _ _ _ _ _ _
  | mask k => exact h.freePt _ _ _ _ _ _
theorem dealPt (i prev N keys sh v x) : Loc l t₀ fun t => (orc c (o t)).dealPt s i prev N keys sh v x :=
  Loc.ite (h.freePt i prev N keys v x)
    (interp_loc c.I _ (fun y => Loc.ite (h.dealTot i prev N keys sh v) (h.strPt i prev keys v y)) x)
theorem mkItem (i prev N keys sh j) : Loc l t₀ fun t => (orc c (o t)).mkItem s i prev N keys sh j :=
  Loc.map (L := c.itemVals s i prev N j) fun v => Loc.comp₂ (· - ·) (h.dealPt i prev N keys sh v j) (h.strm _ _ _ _ _ _)
theorem weighs (i H u) : Loc l t₀ fun t => (orc c (o t)).weighs s i H u := h.colW _ _ _ _ _ _
theorem score (i H) {tot : T → List A} (ht : Loc l t₀ tot) : Loc l t₀ fun t => (orc c (o t)).score s i H (tot t) :=
  Loc.weighted (fun g => h.coefW _ _ _ _ _ g) ht
theorem total (i H) {x : T → Val → A} (hx : ∀ v, Loc l t₀ fun t => x t v) :
    Loc l t₀ fun t => c.total ((orc c (o t)).weighs s i H) s H.prev (x t) :=
  total_loc c s H.prev (fun u => h.weighs i H u) hx
theorem agree (i H j k) : Loc l t₀ fun t => (orc c (o t)).agree s i H j k := by
  have e : ∀ t, (orc c (o t)).agree s i H j k = (decide ((rootOf H j)[s.m]? = some (keyLeaf s H.b i j k)) &&
      (c.totalAt s i H j).any fun tot => decide ((orc c (o t)).score s i H tot + (orc c (o t)).score s i H
        (c.total ((orc c (o t)).weighs s i H) s H.prev fun v => (o t).strm s H.b i j k (.point v)) =
          c.evalAt s.f (H.shown.getD 3 []) j)) := fun _ => rfl
  simp only [e]
  refine Loc.and (.const _) ?_
  cases c.totalAt s i H j with
  | none => exact .const _
  | some tot =>
    exact (Loc.comp₂ (· + ·) (h.score i H (.const tot)) (h.score i H (h.total i H fun v => h.strm _ _ _ _ _ _))).comp
      fun a => decide (a = c.evalAt s.f (H.shown.getD 3 []) j)
theorem totalOk (i H j key item) : Loc l t₀ fun t => (orc c (o t)).totalOk s i H j key item :=
  Loc.comp₂ (fun a b => decide (c.totalAt s i H j = some a ∧ (H.shown.getD 3 []).length = s.f + 1) && b)
    (h.total (c := c) i H (x := fun _ => c.itemAt s i H.prev H.N j item) fun _ => .const _) (h.agree i H j _)
theorem leafOk (i H j k lf) : Loc l t₀ fun t => (orc c (o t)).leafOk .none s i H j k lf := by
  have e : ∀ t, (orc c (o t)).leafOk .none s i H j k lf = (stubOk .none s i H j k lf && c.sliceOk s i H j lf.frag &&
      (c.totalAt s i H j).any fun tot => Faults.none .leafAnyTotal ||
        decide (weighCols ((orc c (o t)).weighs s i H) lf.frag = evalCol tot k)) := fun _ => rfl
  simp only [e]
  refine Loc.and (.const _) ?_
  cases c.totalAt s i H j with
  | none => exact .const _
  | some tot =>
    exact (Loc.weighCols (fun u => h.weighs (c := c) i H u) (.const lf.frag)).comp
      fun a => Faults.none .leafAnyTotal || decide (a = evalCol tot k)
theorem leavesOk (i H j lvs) : Loc l t₀ fun t => (orc c (o t)).leavesOk .none s i H j lvs :=
  Loc.and (.const _) (Loc.all fun lf => h.leafOk i H j lf.h lf)
theorem agreeOn (i H j lvs) : Loc l t₀ fun t => (orc c (o t)).agreeOn s i H j lvs :=
  h.agree i H j ((c.keyFrom s lvs).headD 0)
theorem mkHeader (i prev N keys sh) : Loc l t₀ fun t => (orc c (o t)).mkHeader s i prev N keys sh := by
  let pt (t : T) (x : ℕ) (v : Val) : A := (orc c (o t)).dealPt s i prev N keys sh v x
  let positionRoots (t : T) : List (List (Leaf P A)) := s.positions.map fun j => if j ∈ s.members ∧ j ≠ i then
    c.mkRoot s i prev N j (keyOf keys j) ((orc c (o t)).mkItem s i prev N keys sh j) else []
  let tots (t : T) (ro : List (List (Leaf P A))) : List (Leaf P A) := s.members.map fun j =>
    if j = i ∨ c.itemVals s i prev N j = [] then totLeaf s (prev.length + 1) i 0 [] else
      totLeaf s (prev.length + 1) i j (c.total ((o t).colW s i prev N ro) s prev
        (c.itemAt s i prev N j ((orc c (o t)).mkItem s i prev N keys sh j)))
  let ms (t : T) (roots : List (List (Leaf P A))) : List A :=
    (o t).masked s i prev N roots ((orc c (o t)).dealTot s i prev N keys sh)
  let hd (t : T) (ro roots : List (List (Leaf P A))) (m : List A) : Header P A :=
    ⟨prev, N, roots, m, ((List.range 3).map fun k => (List.range (s.f + 1)).map fun x =>
        ((o t).forms s i prev N roots m k).ev (pt t x)) ++
      [(List.range (s.f + 1)).map fun x => weighted ((o t).coefW s i prev N roots)
        (c.total ((o t).colW s i prev N ro) s prev (pt t x))]⟩
  have h1 : Loc l t₀ positionRoots := Loc.map fun j => Loc.ite ((h.mkItem i prev N keys sh j).comp _) (.const _)
  have h2 (ro) : Loc l t₀ fun t => tots t ro :=
    Loc.map fun j => Loc.ite (.const _) ((total_loc c s prev (fun u => h.colW _ _ _ _ _ u) fun v =>
      (h.mkItem i prev N keys sh j).comp fun it => c.itemAt s i prev N j it v).comp _)
  have h3 (r) : Loc l t₀ fun t => ms t r := by
    filter_upwards [(h.masked s i prev N r ((orc c (o t₀)).dealTot s i prev N keys sh)).ev,
      Loc.list (L := sup s prev) fun v _ => h.dealTot (c := c) i prev N keys sh v] with t e1 e2
    exact (h.maskedDealt t s i prev N r _ _ e2).trans e1
  have h4 (ro r m) : Loc l t₀ fun t => hd t ro r m :=
    Loc.comp₂ (fun a b => (⟨prev, N, r, m, a ++ [b]⟩ : Header P A))
      (Loc.map fun k => Loc.map fun x => h.ev i prev N r m k fun v => h.dealPt i prev N keys sh v x)
      (Loc.map fun x => Loc.weighted (fun g => h.coefW _ _ _ _ _ g)
        (total_loc c s prev (fun u => h.colW _ _ _ _ _ u) fun v => h.dealPt i prev N keys sh v x))
  have h5 (ro r) : Loc l t₀ fun t => hd t ro r (ms t r) := Loc.app (fun t m => hd t ro r m) (h3 r) (h4 ro r _)
  have h6 (ro) : Loc l t₀ fun t => hd t ro (ro ++ [tots t ro]) (ms t (ro ++ [tots t ro])) :=
    Loc.app (fun t tl => hd t ro (ro ++ [tl]) (ms t (ro ++ [tl]))) (h2 ro) (h5 ro _)
  exact Loc.app (fun t ro => hd t ro (ro ++ [tots t ro]) (ms t (ro ++ [tots t ro]))) h1 (h6 _)
theorem ptFrom (i H j key item v) : Loc l t₀ fun t => (orc c (o t)).ptFrom s i H j key item v :=
  (h.strm s H.b i j (key.headD 0) (.point v)).comp fun a => a + c.itemAt s i H.prev H.N j item v
theorem pass (i H j key item) : Loc l t₀ fun t => (orc c (o t)).pass s i H j key item := by
  have polys : Loc l t₀ fun t => (List.range 3).all fun k => decide ((H.shown.getD k []).length = s.f + 1 ∧
      c.evalAt s.f (H.shown.getD k []) j =
        ((o t).forms s i H.prev H.N H.roots H.masked k).ev ((orc c (o t)).ptFrom s i H j key item)) :=
    Loc.all fun k => (h.ev i _ _ _ _ k (h.ptFrom i H j key item)).comp fun a =>
      decide ((H.shown.getD k []).length = s.f + 1 ∧ c.evalAt s.f (H.shown.getD k []) j = a)
  exact Loc.comp₂ (fun b a => b &&
    decide (j ≠ i ∧ j ∈ s.members ∧ key.length = s.f + 1 ∧ item.length = (c.itemVals s i H.prev H.N j).length) &&
    nOk s i H.N && decide (rootOf H j = c.mkRoot s i H.prev H.N j key item) && a &&
    decide ((H.shown.getD 0 []).headD 0 * (H.shown.getD 1 []).headD 0 = (H.shown.getD 2 []).headD 0))
    (h.totalOk i H j key item) polys
theorem passLoose (i H j key item) : Loc l t₀ fun t => (orc c (o t)).passLoose .none s i H j key item := by
  simpa only [passLoose_none] using h.pass i H j key item
theorem rebuilds (i H j lvs) : Loc l t₀ fun t => (orc c (o t)).rebuilds s i H j lvs :=
  h.pass i H j (c.keyFrom s lvs) (c.itemFrom s i H j lvs)
theorem goodFacts (i H j key item) : Loc l t₀ fun t => (orc c (o t)).goodFacts s i H j key item :=
  (Loc.map (L := c.layout s H.prev) (h.ptFrom (s := s) i H j key item)).comp fun xs =>
    [Fact.good s i H key item, Fact.pts s i H xs]
theorem passers (i H) : Loc l t₀ fun t => (orc c (o t)).passers s i H := Loc.filter fun _ => h.rebuilds _ _ _ _
theorem boundPt (i H j v) : Loc l t₀ fun t => (orc c (o t)).boundPt s i H j v :=
  h.ptFrom i H j (c.boundKey s H j) (c.itemFrom s i H j (headLeaves s H j)) v
theorem truePt (x i H v) : Loc l t₀ fun t => (orc c (o t)).truePt s x i H v :=
  Loc.app (fun t (L : List ℕ) => c.I.interp (L.take (s.f + 1)) (fun j => (orc c (o t)).boundPt s i H j v) x) (h.passers i H)
    (interp_loc _ _ (fun j => h.boundPt i H j v) x)

variable {η : Shape} (V : Step → List A)
theorem liveAttempts : Loc l t₀ fun t => (orc c (o t)).liveAttempts s η V :=
  Loc.filter (L := List.range (c.circ.nattempts s η)) fun r => h.live s η (valsOn V (c.preSteps s η)) r
theorem accepted (r) : Loc l t₀ fun t => (orc c (o t)).accepted .none s η V r :=
  (h.accepts s η (valsOn V (c.circ.reads s η (.lam r))) r).comp fun a => !c.voided s η V r && (false || a)
theorem picked (L r) : Loc l t₀ fun t => (orc c (o t)).picked .none s η L V r :=
  Loc.and (h.accepted V r) ((Loc.all (L := c.attemptSetAttempts L (c.attemptSetOf L r)) fun r' =>
    (h.accepted (c := c) (s := s) (η := η) V r').comp fun a => decide (r ≤ r') || !a).comp fun a => false || a)
theorem attemptResult (m r) : Loc l t₀ fun t => (orc c (o t)).attemptResult s η m V r :=
  h.result s η m (valsOn V (.lam r :: c.circ.reads s η (.lam r))) r
theorem settleReads (L r) : Loc l t₀ fun t => (orc c (o t)).settleReads .none s η L V r :=
  (h.picked V L r).comp fun a => c.testReads s η V r ++ if a then [.lam r] else []
theorem attemptSetSigns (L m k) : Loc l t₀ fun t => (orc c (o t)).attemptSetSigns .none s η L V m k :=
  Loc.any (L := c.attemptSetAttempts L k) fun r => Loc.and (h.picked V L r) ((h.attemptResult V m r).comp Option.isSome)
theorem serves (msgOf L) : ∀ k, Loc l t₀ fun t => (orc c (o t)).serves .none s η msgOf L V k
  | 0 => .const _
  | k + 1 => Loc.bind (serves msgOf L k) fun j => Loc.omap (.const (msgOf j)) fun m =>
      (h.attemptSetSigns V L m k).comp fun a => if a then j + 1 else j
theorem runsAttempt (L st) : Loc l t₀ fun t => (orc c (o t)).runsAttempt .none s η L V st := by
  cases st with
  | lam r => exact (h.picked V L r).comp fun a => (false || decide (r ∈ L)) && a
  | _ => exact .of_all fun _ => rfl
theorem needList (st) : Loc l t₀ fun t => (orc c (o t)).needList .none s η V st := by
  unfold Ctx.needList
  cases st.attemptNo with
  | none => exact .of_all fun _ => rfl
  | some r =>
    exact Loc.app (fun t L => c.preSteps s η ++ c.circ.reads s η st ++ c.pickReads s η L V st ++
        (L.filter fun r' => decide (c.attemptSetOf L r' < c.attemptSetOf L r)).flatMap ((orc c (o t)).settleReads .none s η L V))
      (h.liveAttempts V) (Loc.append (.const _) (Loc.flatMap fun r' => h.settleReads V _ r'))
theorem servedBy (msgOf st) : Loc l t₀ fun t => (orc c (o t)).servedBy .none s η msgOf V st := by
  unfold Ctx.servedBy
  cases st.attemptNo with
  | none => exact .const _
  | some r =>
    exact Loc.app (fun t L => if (orc c (o t)).runsAttempt .none s η L V st then
        (orc c (o t)).serves .none s η msgOf L V (c.attemptSetOf L r) else none) (h.liveAttempts V)
      (Loc.cond (h.runsAttempt V _ st) (h.serves V msgOf _ _) (.const _))
omit V in
theorem needs (msgOf look st) : Loc l t₀ fun t => (orc c (o t)).needs .none s η msgOf look st :=
  Loc.comp₂ (fun (sts : List Step) (j : Option ℕ) => if sts.all fun u => (look u).isSome then j.map fun j => (j, sts) else none)
    (h.needList (valuation look) st) (h.servedBy (valuation look) msgOf st)

omit V
theorem newChunk (η vals k j) {x : T → Wire → A} (hx : Loc l t₀ x) :
    Loc l t₀ fun t => (orc c (o t)).newChunk s η vals (x t) k j :=
  Loc.comp₂ (fun (φ : Form K A Wire) (x : Wire → A) =>
    (c.newVal s η vals x k + ((List.range' 1 s.d').map fun g => (j : A) ^ g * x (c.coefWire s η k g)).sum, φ.ev (onFirst x)))
    (h.bits s η vals k j) hx
theorem newShare (η vals j) {x : T → Wire → A} (hx : Loc l t₀ x) :
    Loc l t₀ fun t => (orc c (o t)).newShare s η vals (x t) j :=
  Loc.map fun k => h.newChunk η vals k j hx
theorem comsVals (η vals acks) {x : T → Wire → A} (hx : Loc l t₀ x) :
    Loc l t₀ fun t => (orc c (o t)).comsVals .none s η vals acks (x t) := by
  have e t : (orc c (o t)).comsVals .none s η vals acks (x t) =
      (s.positions'.flatMap fun j => flat (((orc c (o t)).newShare s η vals (x t) j).map c.com)) ++
        ((unacked s acks ++ []).flatMap fun j => flat ((orc c (o t)).newShare s η vals (x t) j)) ++ [] := rfl
  simp only [e]
  exact Loc.append (Loc.append (Loc.flatMap fun j => (h.newShare η vals j hx).comp fun sh => flat (sh.map c.com))
    (Loc.flatMap fun j => (h.newShare η vals j hx).comp flat)) (.const _)
theorem reshareVals (η pub st) {x : T → Wire → A} (hx : Loc l t₀ x) :
    Loc l t₀ fun t => (orc c (o t)).reshareVals .none s η pub st (x t) := by
  cases st with
  | coms => exact h.comsVals η pub.vals (pub.acks.getD []) hx
  | rho => exact Loc.comp₂ (fun (L : List (Form K A ℕ)) (x : Wire → A) => L.map fun φ => φ.ev fun k => x (.key k)) h.omega hx
  | pub =>
    exact Loc.comp₂ (fun (L : List (Form K A ℕ)) (x : Wire → A) => L.map fun φ => φ.ev fun k => x (.key k))
      (h.tee (valsAt pub.vals .rho)) hx
  | _ => exact .const _
theorem preVals (vals k) {x : T → Wire → A} (hx : Loc l t₀ x) :
    Loc l t₀ fun t => (orc c (o t)).preVals s η vals k (x t) :=
  Loc.ite (p := c.circ.mode s η k = .mul)
    (Loc.comp₂ (fun (L : List (Form K A Wire × Form K A Wire × Form K A Wire)) (x : Wire → A) =>
      L.map fun p => p.1.ev (onFirst x) * p.2.1.ev (onFirst x) - p.2.2.ev (onFirst x)) (h.prods s η vals k) hx)
    (Loc.comp₂ (fun (L : List (Form K A Wire)) (x : Wire → A) => L.map fun φ => φ.ev (onFirst x)) (h.cforms s η none vals (.pre k)) hx)
variable {pt : T → ℕ → Header P A → Val → A} (hp : ∀ i H v, Loc l t₀ fun t => pt t i H v)
include hp
theorem stepVals (pub st) : Loc l t₀ fun t => (orc c (o t)).stepVals .none s pub st (pt t) := by
  have hx := wires_loc' c o s pub hp
  have late st : Loc l t₀ fun t => ((o t).circ.forms s (c.shapeOn .none s pub) pub.msg pub.vals st).map
      fun φ => φ.ev ((orc c (o t)).wires .none s pub (pt t)) :=
    Loc.comp₂ (fun (L : List (Form K A Wire)) (x : Wire → A) => L.map fun φ => φ.ev x) (h.cforms _ _ _ _ _) hx
  cases st with
  | pre k => exact h.preVals (c := c) (s := s) (η := c.shapeOn .none s pub) pub.vals k hx
  | give => exact .const _
  | coms => exact h.reshareVals (c := c) (s := s) (c.shapeOn .none s pub) pub .coms hx
  | rho => exact h.reshareVals (c := c) (s := s) (c.shapeOn .none s pub) pub .rho hx
  | pub => exact h.reshareVals (c := c) (s := s) (c.shapeOn .none s pub) pub .pub hx
  | w r => exact late _
  | psi r => exact late _
  | lam r => exact late _
theorem giveVals (pub j) : Loc l t₀ fun t => (orc c (o t)).giveVals .none s pub j (pt t) := by
  have e t : (orc c (o t)).giveVals .none s pub j (pt t) =
      (orc c (o t)).newShare s (c.shapeOn .none s pub) pub.vals ((orc c (o t)).wires .none s pub (pt t)) j := rfl
  simp only [e]
  exact h.newShare _ pub.vals j (wires_loc' c o s pub hp)
theorem chkOn (pub st j dg) : Loc l t₀ fun t => (orc c (o t)).chkOn .none s pub st j dg (pt t) :=
  Loc.comp₂ (· + ·) (Loc.comp₂ weighted (h.digestW dg) (h.stepVals hp pub st)) ((wires_loc' c o s pub hp).comp fun x =>
    ((List.range' 1 s.f).map fun i => (j : A) ^ i * x (c.circ.nu s (c.shapeOn .none s pub) st i)).sum)
theorem checkOn (pub st j dg) : Loc l t₀ fun t => (orc c (o t)).checkOn .none s pub st j dg (pt t) :=
  Loc.app (fun t u => (orc c (o t)).mkCheck s (c.shapeOn .none s pub) pub st j dg u ((orc c (o t)).wires .none s pub (pt t)))
    (h.chkOn (c := c) (s := s) hp pub st j dg)
    (Loc.app (fun t x => (orc c (o t)).mkCheck s (c.shapeOn .none s pub) pub st j dg _ x) (wires_loc' c o s pub hp)
      ((Loc.ite (h.chkMasked _ _ _ _ _ _ _ _) (.const [])).comp fun m => (⟨some dg, [], [_], m⟩ : Proof P A)))
theorem endsOn (pub st run j pf) : Loc l t₀ fun t => (orc c (o t)).endsOn .none s pub st run j pf (pt t) :=
  Loc.ite (Loc.map (L := List.range 3) fun k => Loc.comp₂ Form.ev (h.chkForms s (c.shapeOn .none s pub) pub st j pf k) (wires_loc' c o s pub hp))
    (Loc.map (L := List.range 3) fun k => Loc.comp₂ Form.ev (h.mulForms s (c.shapes .none s pub.deals) pub st j pf k) (wires_loc' c o s pub hp))
end Reads
end Gyre.Async.Coupling.Cover
