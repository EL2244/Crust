import Refine.SeedEngineFirm.Statement.Ends
import Refine.SeedEngineFirm.Statement.Replay
import Refine.SeedEngineFirm.Statement.Plans
/-! # A dead batch: the rules on its plan, and how the code holds the search -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open seed_engine.program.firm (Test Last Summed Tallied)
namespace Dispute
open seed_engine.firm.dispute

/-! ## Rules -/
/-- A lane that a given wire of this ring reads, with its factor. -/
def ReadOk (P : Plan) (ring : Ring) (a : At × ℕ) : Prop := a.2 < [2, q, 1021, 2 ^ 32].getD (classOf ring) 0 ∧ match a.1 with
  | .lane w i => w < P.nodes.val.length ∧ i < (node P w).count.val ∧ classOf (node P w).ring = classOf ring
  | .carried n => n < cap
/-- A firm batch with len digests, whose lines read no lane numbers. The signing layer reads given wires as lanes of their class. -/
structure Rules (b : Seen) (len : ℕ) : Prop where
  plan : FirmOk b.P ∧ b.P.run = false ∧ rounds b.P ≤ len ∧ (b.P.nodes.val.map (·.count.val)).sum < 2 ^ 56
  values : ∀ L ∈ b.P.lines.val, ∀ u ∈ L.public, ∀ l, b.x.publics u.val ≠ .lanes l
  link : if b.P.link.isSome then b.link.isSome ∧ Trace.drawn b.P b.x b.rid = b.link else b.link = none
  reads : ∀ w < b.P.own_wires.val, ∀ i < (node b.P w).count.val, (node b.P w).op = .Given → ¬ IsWhole (node b.P w).ring →
    (b.reads w i).1.length < cap ∧ ∀ a ∈ (.carried 0, (b.reads w i).2) :: (b.reads w i).1, ReadOk b.P (node b.P w).ring a
/-- All public vectors are there. -/
def Shown (b : Seen) : Prop := ∀ u < b.P.publics.val.length, (b.x.publics u).There
variable {R T : Type} [CommRing R] (C : Dead R T)
/-- The test of the view lies in this ring, and w and z are its weights and coins. -/
def Tested (v : View R) : Prop := v.test < (tallies v.P)[0]!.tests.val.length ∧ v.t.ring = C.whole ∧
  (∃ j, Slots.weights C.toField v.P v.t (coinsOf (v.views v.t.weighed.val) 0 C.whole) 0 = some (v.w, j)) ∧
  ∀ l < v.t.levels.val.length, ∃ j, C.draw (coinsOf (v.views (v.t.weighed.val + (l + 1))) 0 C.whole) 1 0 = some ([v.z l], j)
/-- One entry for each preparer. -/
def ByRank (P : Plan) {α : Type} (l : List α) : Prop := l.length = (members (preparers P)).card
/-- The shape of a state: the open question names something in the view, and what waits has one entry for each preparer, or two on a pair or a key. -/
structure Walk.Ok (v : View R) (W : Walk R) : Prop where
  factors : ByRank v.P W.factors ∧ ∀ f ∈ W.factors, f.length = v.P.terms.slots.val
  ask : W.ask.test = v.test ∧ W.ask.n.length = 5 ∧ W.asked &&& preparers v.P = W.asked
  wait : let n (i : ℕ) := W.ask.n[i]!; let all := W.asked = preparers v.P
    match W.wait with
    | .start => all
    | .levels left sums => all ∧ v.t.levels.val ≠ [] ∧ left.length = v.t.lasts.val.length ∧ sums.length = v.P.terms.slots.val ∧
        ∀ y ∈ left ++ sums, ByRank v.P y
    | .sum y => W.ask.kind = 2 ∧ all ∧ ByRank v.P y ∧ (∃ S ∈ sumOf C v (n 0) (n 1) (n 2), n 3 < n 4 ∧ n 4 ≤ S.terms.length) ∨
        W.ask.kind = 3 ∧ all ∧ ByRank v.P y ∧ n 0 < n 1 ∧ n 1 ≤ (rows v).length ∨
        W.ask.kind = 7 ∧ C.whole = .F ∧ W.asked = n 0 ∧ (members (n 0)).card = 2 ∧ y.length = 2 ∧ n 1 < n 2 ∧ n 2 ≤ (shared v.P (n 0)).length
    | .term y => all ∧ ByRank v.P y ∧ (Slots.order v.t)[n 2]? = some (n 0) ∧ n 1 < (line v.P (n 0)).count.val
    | .part y => all ∧ ByRank v.P y ∧ n 0 < v.P.lines.val.length ∧ C.narrow (line v.P (n 0)).ring ∧ n 1 < (line v.P (n 0)).count.val
    | .pads y => ByRank v.P y ∧ n 0 < v.P.steps.val.length ∧ W.asked = (step v.P (n 0)).senders.val ∧ n 1 < (step v.P (n 0)).count.val ∧
        classOf (step v.P (n 0)).ring = C.cls
    | .ties y => all ∧ v.t.gap.val ≠ [] ∧ y.length = v.P.terms.slots.val ∧ ∀ z ∈ y, ByRank v.P z
    | .claim q x y => (members W.asked).card = 2 ∧ Bounded q ∧ x.length < 2 ^ 56 ∧ y.length < 2 ^ 56
    | .key q x y => Bounded q ∧ x.by' < v.P.terms.n.val ∧ y.by' < v.P.terms.n.val
    | .over => True
/-- The relay has taken all messages of the batch. -/
def Logged (P : Plan) (log : ℕ → ℕ → Bytes) : Prop := ∀ h ∈ listed (preparers P),
  (∀ r, 1 ≤ r → r ≤ rounds P → (log r (rank P h)).length = sentFirm P r h) ∧
  ∀ p < P.steps.val.length, ∀ c ∈ carrier P p, c.load.senders.testBit h → (vectorOf log P p c h).isSome

/-! ## Readings -/
def atOf : Read → At
  | .Lane w i => .lane w.val i.val
  | .Carried n => .carried n.val
def rowOf : firm.dispute.Basic → Row
  | .Join => .join
  | .Word ring => .word ring
  | .Lane w i => .lane w.val i.val
  | .Carried ring n => .carried ring n.val
def askOf (a : asks.Ask) : Ask := ⟨a.kind.val, a.test.val, nats a.n.val⟩
/-- A wire of this class reads the carried value n. -/
def Carries (b : Seen) (n : ℕ) : Prop := ∃ w i, classOf (node b.P w).ring = C.cls ∧ ∃ a ∈ (b.reads w i).1, a.1 = .carried n
/-- u shows the batch b, and the signing layer reads given wires and holds carried points as these functions say. -/
def Sees (u : sums.View) (b : Seen) : Prop := u.plan = b.P ∧ bytes u.rid.val = b.rid ∧
  (∀ r < u.views.val.length, Slots.view u.views r = b.views r) ∧ Shows b.P u.store.publics.val b.x.publics
def IsOuter {O : Type} (I : Outer O) (o : O) (b : Seen) : Prop := ∀ (w : Wire) (i : Usize), w.val < b.P.own_wires.val →
  i.val < (node b.P w.val).count.val → (node b.P w.val).op = .Given → ¬ IsWhole (node b.P w.val).ring →
  I.reads o w i ⦃ l c => (l.val.map fun a => (atOf a.1, a.2.val), c.val) = b.reads w.val i.val ⦄
def IsHeld {H : Type} (b : Seen) (I : Held H) (h : H) (carried : ℕ → Option R) : Prop := ∀ n : Usize, Carries C b n.val →
  if C.Wide then I.carried_wide h n ⦃ r => r.map (C.ofCoords <| nats ·.val) = carried n.val ⦄
  else I.carried h n ⦃ r => r.map (small C ·.val) = carried n.val ∧ ∀ a ∈ r, a.val < C.top ⦄
/-- A value holds y in its whole form, and in its small form unless it is whole. -/
def IsValue (whole : Prop) (v : sums.Value T) (y : R) : Prop :=
  C.Is v.whole y ∧ if whole then nats v.small.val = List.replicate 8 0 else C.IsPt v.small y
/-- The terms of a block, on the table of factors f. -/
def blockTerms (f : List R) (a : sums.Block T) : List (At × R) := (List.range a.count.val).map fun i =>
  (.lane a.wire.val (a.first.val + i), C.el a.scale * a.one.elim 1 (fun k => f.getD (k.val + i) 0) * a.two.elim 1 fun k => f.getD (k.val + i) 0)
def IsSum (s : sums.Sum T) (y : Sum R) : Prop := (∀ a ∈ s.table.val ++ s.blocks.val.map (·.scale) ++ s.carried.val.map (·.2), C.good a) ∧
  nats s.starts.val = (List.range (s.blocks.val.length + 1)).map (fun k => ((s.blocks.val.take k).map (·.count.val)).sum) ∧
  (∀ a ∈ s.blocks.val, ∀ k ∈ a.one.toList ++ a.two.toList, k.val + a.count.val ≤ s.table.val.length) ∧ C.Is s.constant y.constant ∧
  y.terms = s.blocks.val.flatMap (blockTerms C (s.table.val.map C.el)) ++ s.carried.val.map fun a => (.carried a.1.val, C.el a.2)
def IsCache (c : sums.Cache) (b : Seen) : Prop :=
  let pairs (l : alloc.vec.Vec (Option (Wire × Public))) := l.val.map (·.map fun a => (a.1.val, a.2.val))
  pairs c.shown = (List.range b.P.nodes.val.length).map (shownOf b.P) ∧ pairs c.masks = (List.range b.P.nodes.val.length).map (maskOf b.P) ∧
  c.places.val.map (·.map (·.val)) = (List.range b.P.lines.val.length).map (placeOf b.P) ∧
  c.lines.val.map (·.map (·.val)) = (List.range b.P.steps.val.length).map (lineOf b.P) ∧
  ∀ t ∈ c.trace, ∃ y ∈ b.link, ∃ L ∈ b.P.link, Trace.IsTrace b.P y.1 (b.views (L.after.val + 3)) y.2 t
/-- Lists of lists of elements. -/
def AllAre (l : alloc.vec.Vec (alloc.vec.Vec T)) (y : List (List R)) : Prop := List.Forall₂ (C.Are ·.val) l.val y
def IsPublic (a : asks.Public T) (v : View R) : Prop :=
  let n := (Slots.order v.t).length
  let basis (k : ℕ → ℕ) := (List.range v.t.levels.val.length).map fun l =>
    (List.range (k (Slots.blocks v.t l))).map fun m => lag C.nodes (k (Slots.blocks v.t l)) m (v.z l)
  a.test.val = v.test ∧ nats a.rows.lines.val = Slots.order v.t ∧ nats a.rows.starts.val = (List.range n).map (Slots.before C.toField v.P v.t) ∧
  C.Are a.rows.weights.val v.w ∧
  nats a.rows.before.val = (List.range (n + 1)).map (fun k => (((Slots.order v.t).take k).map fun i => (line v.P i).count.val).sum) ∧
  AllAre C a.near (basis id) ∧ AllAre C a.far (basis (2 * · - 1)) ∧
  ∀ s ∈ a.last, ∃ y ∈ sumOf C v (nats s.1.val)[0]! (nats s.1.val)[1]! (nats s.1.val)[2]!, IsSum C s.2 y
/-- The weights of the first f + 1 preparers at the points of the others and at the slots. -/
def IsCurve (a : field.Curve T) (P : Plan) : Prop :=
  let first := (listed (preparers P)).take (P.terms.f.val + 1)
  let row (y : R) := first.map fun j => C.at' (first.map (2 ^ ·)).sum j y
  a.f = P.terms.f ∧ AllAre C a.rest (((listed (preparers P)).drop (P.terms.f.val + 1)).map fun j => row (C.point j)) ∧
  AllAre C a.slots ((List.range P.terms.slots.val).map fun s => row (C.slot P.terms s))
/-- whole tells the form of the terms at a place. -/
def IsWait (whole : Prop) : walk.Wait T → Wait R → Prop
  | .Start, .start | .Over, .over => True
  | .Levels a b, .levels x y => AllAre C a x ∧ AllAre C b y
  | .Sum a, .sum x | .Term a, .term x => C.Are a.val x
  | .Part a, .part x => List.Forall₂ C.IsPt a.val x
  | .Pads a, .pads x => List.Forall₂ (IsValue C whole) a.val x
  | .Ties a, .ties x => AllAre C a x
  | .Claim q a, .claim s x y => siteIn q = s ∧ bytes a.1.val = x ∧ bytes a.2.val = y
  | .Key q a, .key s x y => siteIn q = s ∧ a.val.map entryIn = [x, y]
  | _, _ => False
def IsWalk (a : walk.Walk T) (v : View R) (W : Walk R) : Prop := IsPublic C a.public v ∧ IsCurve C a.curve v.P ∧
  nats a.all.val = listed (preparers v.P) ∧ AllAre C a.factors W.factors ∧ askOf a.ask = W.ask ∧ a.asked.val = W.asked ∧
  IsWait C (IsWhole (step v.P W.ask.n[0]!).ring) a.wait W.wait
def IsNext (m : ℕ) : firm.dispute.Next → Next R → Prop
  | .Ask U b, .ask V y => U.val = V ∧ bytes b.val = y
  | .Key b, .key y => bytes b.val = y
  | .Accounts row d, .accounts r ring y => rowOf row = r ∧ List.Forall₂ (C.IsLane m ring) d.val y
  | .End (.Named U), .named V | .End (.Late U), .late V => U.val = V
  | .End .Order, .order => True
  | _, _ => False
/-- a holds what the preparer brings, in the shape of the test. -/
structure IsOwn (a : answer.Own T) (v : View R) (o : Own R) : Prop where
  names : a.me.val = o.me ∧ o.me ∈ members (preparers v.P) ∧ bytes a.setup.val = o.setup
  pairs : a.crew.pairs.val.length = v.P.terms.n.val ∧ ∀ l < v.P.terms.n.val, (keyList a.crew.pairs)[l]! = o.pairs l
  covers : nats a.crew.sets.val = (crewSets v.P.terms (preparers v.P)).filter (·.testBit o.me) ∧
    a.crew.covers.val.length = a.crew.sets.val.length ∧ (nats a.crew.sets.val).zip (keyList a.crew.covers) = o.covers
  values : Slots.IsReplay C.toField a.replay o.replay ∧ C.Is a.word o.word ∧ C.Are a.gap.val o.gap
  shape : (∀ l ∈ [o.replay.first, o.replay.x, o.replay.y, o.replay.rows], l.length = v.P.terms.slots.val) ∧
    o.replay.terms.length < cap ∧ o.replay.levels.map List.length = (nats v.t.blocks.val).map (2 * · - 2)
/-- The store holds the points of each wire, or those of the wire into which a mask has moved. -/
def Stored (s : store.Store) (b : Seen) : Prop :=
  Stands b.P s b.x ∧ ∀ w < b.P.nodes.val.length, (b.x.points w).There ∨ ∃ a ∈ maskOf b.P w, (b.x.points a.1).There
/-- Lines and blinds of the test read no such mask. -/
def Kept (v : View R) : Prop :=
  (∀ k ∈ Slots.order v.t, ∀ i < (line v.P k).count.val, ∀ a ∈ reads v.P (line v.P k) i, (v.x.points a.1).There) ∧
  (∀ k ∈ Slots.order v.t, ∀ d ∈ (line v.P k).dot, (v.x.points d.left.wire.val).There ∧ (v.x.points d.right.wire.val).There) ∧
  Slots.BlindsThere v.P v.t v.x

end Dispute
end Refine.SeedEngineFirm
