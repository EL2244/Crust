import Refine.LargeEngine.Statement.Supply
/-! # Places

What parties and the coordinator share on places (sections 3 to 5, 7 and 8 of specs/large-engine.md): the order in a round, forms, derived wires and
the stages of a batch. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Common (Bytes)
open large_engine.program (Plan Step To Form Star Op Wire)
open large_engine.places (Stage)

/-! ## Classes and counts -/
/-- Places of one kind and ring in a round: 0 for gates, 1 for lifts and 2 for a place by values. -/
structure Class where
  kind : ℕ
  ring : Ring
  steps : List ℕ
  lanes : ℕ
def kindNumber (s : Step) : ℕ := match s.kind with | .Gate _ => 0 | .Lift .. => 1 | .Values .. => 2
/-- Gates by ring, lifts by ring, and then each place by values. -/
def classes (P : Plan) (round : ℕ) : List Class := (List.range 3).flatMap fun kind => [Ring.Bit, .Small, .Wide, .Q].flatMap fun ρ =>
  let l := (List.range P.steps.val.length).filter fun i => let s := stepAt P i; s.round.val = round ∧ s.ring = ρ ∧ kindNumber s = kind
  if kind = 2 then l.map fun i => ⟨kind, ρ, [i], (stepAt P i).count.val⟩
  else if l = [] then [] else [⟨kind, ρ, l, (l.map fun i => (stepAt P i).count.val).sum⟩]
def classOf (c : places.Class) : Class := ⟨c.kind.val, c.ring, nats c.steps.val, c.lanes.val⟩
/-- The runs of a chosen vector that holder j deals. -/
def dealtBy (P : Plan) (i j : ℕ) : Runs := match (nodeAt P i).op with
  | .Chosen run => let count := (nodeAt P i).count.val
    let l := ((List.range (upTo count run.val)).filter fun k => Deals P.terms run.val (k * run.val) j).map fun k =>
      (k * run.val, min run.val (count - k * run.val))
    (l, (l.map (·.2)).sum)
  | _ => ([], 0)
/-- The planes of values that a place by values sends, and those of its new wires. -/
def sentPlanes (P : Plan) (s : Step) : ℕ := match s.kind with
  | .Values (.Same _) _ | .Values .Level _ => 1
  | .Values .Load _ => lanes s.ring
  | _ => P.terms.slots.val * lanes s.ring
def heldPlanes (s : Step) : ℕ := match s.kind with | .Values .Rows _ | .Values .Slots _ => lanes s.ring | _ => 1

/-! ## Values between a place and its new wires -/
/-- The plane and the wire of value v of lane i. -/
def spot (ρ : Ring) (aimAt : To) (count v i : ℕ) : ℕ × ℕ := match aimAt with
  | .Rows => (i % 4, (v * count + i) / 4)
  | .Slots => (v % lanes ρ, v / lanes ρ * count + i)
  | _ => (0, v * count + i)
/-- Adds a times the values to the wires, or the reverse. -/
def toWires (ρ : Ring) (aimAt : To) (values wires : Grid) (a : ℤ) : Grid := ⟨wires.planes, wires.count, fun c k => wires.val c k +
  ∑ v ∈ range values.planes, ∑ i ∈ range values.count, if spot ρ aimAt values.count v i = (c, k) then a * values.val v i else 0⟩
def fromWires (ρ : Ring) (aimAt : To) (values wires : Grid) (a : ℤ) : Grid := ⟨values.planes, values.count, fun v i =>
  values.val v i + a * wires.val (spot ρ aimAt values.count v i).1 (spot ρ aimAt values.count v i).2⟩
/-- The points in the next narrower ring. -/
def image : Vector → Vector
  | some (.Huge, g) => some (.Wide, g)
  | some (.Wide, g) => some (.Small, g)
  | _ => none
/-- For a target that keeps values in their slots, the plane and the wire of value v of lane i. -/
def seat (aimAt : To) (count v i : ℕ) : ℕ × ℕ := match aimAt with
  | .Coordinates per => (8 * (v / 4) + i % per.val, (v % 4 * count + i) / per.val)
  | .Level => (i % 8, i / 8)
  | _ => (v / 4, v % 4 * count + i)
/-- The rows that read these planes from points under weights: traces for wide targets, and else out_0. -/
def seats (t : Terms) (ρ : Ring) (aimAt : To) (y : List (Pt ρ)) : Mat :=
  let (all, slots) := (expand ρ y (y.length / t.slots.val), if aimAt = .Level then 1 else t.slots.val)
  if Widens aimAt then ⟨8 * slots, all.cols, fun r k => ∑ c ∈ range 8, traceAt ρ (r % 8 + c) 1 * all.val (8 * (r / 8) + c) k⟩
  else ⟨slots, all.cols, fun r k => ∑ c ∈ range 8, laneOut ρ 0 c * all.val (8 * r + c) k⟩

/-! ## Forms and derived wires -/
/-- The planes of vector w. -/
def wireAt (x : List Vector) (w : Wire) : Grid := (x.getD w.val none).grid
/-- Vector w stands in this ring with these lanes. -/
def StandsAt (x : List Vector) (w : ℕ) (ρ : Ring) (count : ℕ) : Prop :=
  ∃ g, x.getD w none = some (ρ, g) ∧ g.planes = coords ρ ∧ g.count = count
/-- Lane i of a star: coefficient i mod p of the sum over its runs of x(X) s(1 / X) modulo X^p + 1. -/
def starPoint (ρ : Ring) (x : List Vector) (s : Star) (i : ℕ) : Pt ρ :=
  let (p, a, b) := (s.period.val, wireAt x s.x, wireAt x s.s)
  ∑ l ∈ range s.runs.val, ∑ k ∈ range p, let first := (i / p * s.runs.val + l) * p
    (if k + i % p < p then 1 else -1) * a.point ρ 0 (first + (k + i % p) % p) * b.point ρ 0 ((first + k) % b.count)
/-- **The points of a form.** -/
def form (ρ : Ring) (x : List Vector) (f : Form) (count : ℕ) : Grid := match f.star with
  | some s => .ofPoints ρ count (starPoint ρ x s)
  | none => let g := Grid.ofPoints ρ count fun i => (f.products.val.map fun y => (wireAt x y.1).point ρ 0 i * (wireAt x y.2).point ρ 0 i).sum
    (f.linear.map fun w => g.addScaled (wireAt x w) 1).getD g
/-- The wires of a form stand. -/
def Feeds (ρ : Ring) (x : List Vector) (f : Form) (count : ℕ) : Prop := count < 2 ^ 44 ∧ match f.star with
  | some s => 1 ≤ s.period.val ∧ s.period.val ≤ 256 ∧ s.period.val ∣ count ∧ ∃ a b, StandsAt x s.x.val ρ a ∧ StandsAt x s.s.val ρ b ∧
      count * s.runs.val ≤ a ∧ 1 ≤ b
  | none => ∀ w ∈ formWires f, StandsAt x w.val ρ count
/-- The points of a sum, parity, image, part, join or pick. -/
def derived (P : Plan) (x : List Vector) (i : ℕ) : Vector :=
  let n := nodeAt P i
  let (ρ, count) := (n.ring, n.count.val)
  match n.op with
  | .Sum l a => some (ρ, ⟨coords ρ, count, fun c k => (if c = 0 then (a.val : ℤ) else 0) + (l.val.map fun y => y.2.val * (wireAt x y.1).val c k).sum⟩)
  | .Parity w => some (.Bit, parity (nodeAt P w.val).ring (wireAt x w))
  | .Cast w => image (x.getD w.val none)
  | .Part w a => some (ρ, (wireAt x w).part a.val count)
  | .Join l => some (ρ, (l.val.foldl (init := (Grid.zero (coords ρ) count, 0)) fun y w => (y.1.addAt y.2 (wireAt x w), y.2 + countAt P w)).1)
  | .Pick w l => some (ρ, ⟨coords ρ, count, fun c k => let y := l.val.getD k (0#usize, false)
      (if y.2 then -1 else 1) * (wireAt x w).val c y.1.val⟩)
  | _ => none
/-- **All such vectors that stand after this round,** in order. -/
def derive (P : Plan) (x : List Vector) (round : ℕ) : List Vector :=
  (List.range P.nodes.val.length).foldl (init := x) fun x i =>
    if (nodeAt P i).ready.val ≤ round ∧ x.getD i none = none then x.set i (derived P x i) else x
def Derived : Op → Prop | .Sum .. | .Parity _ | .Cast _ | .Part .. | .Join _ | .Pick .. => True | _ => False
/-- Each vector is missing or has its ring and lanes, and those that p names stand. -/
def Filled (P : Plan) (x : List Vector) (p : ℕ → Prop) : Prop := x.length = P.nodes.val.length ∧ ∀ i < x.length,
  (x.getD i none = none ∧ ¬ p i) ∨ StandsAt x i (nodeAt P i).ring (nodeAt P i).count.val

/-! ## Stages -/
def stage (P : Plan) (r : ℕ) : Stage :=
  if r = 1 then .Deal else if r ≤ P.last.val then .Places else if r = P.last.val + 1 then .Notes
  else if r + 3 < rounds P then .Level (word (r - P.last.val - 2))
  else if r ≤ rounds P then [Stage.Last, .Blind, .Form, .Echo].getD (rounds P - r) .Over else .Over
/-- The rings, planes and lanes of the public values of a round of the check. -/
def shown (P : Plan) (s : Stage) : List (Ring × ℕ × ℕ) := P.tests.val.flatMap fun T => T.rows.toList.flatMap fun R => match s with
  | .Level l => if l.val < R.blocks.val.length then [(T.ring, 1, degreeOf T.ring * (2 * (nats R.blocks.val)[l.val]! - 2))] else []
  | .Form => [(T.ring, P.terms.slots.val * coords T.ring, degreeOf T.ring)]
  | .Blind => [(T.ring, 1, degreeOf T.ring)]
  | _ => []
/-- The ring, lanes and degree of each part of the list of the test of form, or of the last list. -/
def listedParts (P : Plan) (s : Stage) : List (Ring × ℕ × ℕ) := (P.tests.val.filter fun T => s = .Form ∨ T.rows.isSome).map fun T =>
  (T.ring, degreeOf T.ring / coords T.ring, if s = .Form then deg P.terms else P.terms.f.val)

/-! ## Claims -/
/-- **Orders, counts and stages of a plan.** -/
def Ordered : Prop := Words64 → ∀ P, Formed P → (∀ r : Usize, places.classes P r ⦃ x => x.val.map classOf = classes P r.val ⦄ ∧
    (r.val < 2 ^ 62 → places.stage P r ⦃ x => x = stage P r.val ⦄) ∧
    places.drawn P r ⦃ x n => nats x.val = drawnOf P r.val ∧ n.val = drawnLanes P r.val ⦄) ∧
  (∀ i j : Usize, i.val < P.nodes.val.length → j.val < P.terms.n.val → places.dealt_by P i j ⦃ x => runsOf x = dealtBy P i.val j.val ⦄) ∧
  (∀ s, places.sent P s ⦃ x => x.val = sentPlanes P s ⦄ ∧ places.held s ⦃ x => x.val = heldPlanes s ⦄) ∧
  (∀ a b, places.Stage.Insts.CoreCmpPartialEqStage.eq a b = .ok (decide (a = b))) ∧
  ∀ s, places.shown P s ⦃ x => x.val.map (fun y => (y.1, y.2.1.val, y.2.2.val)) = shown P s ⦄ ∧
    places.listed P s ⦃ x => x.val.map (fun y => (y.ring, y.count.val, y.degree.val)) = listedParts P s ⦄
/-- **Values between a place and its wires.** -/
def Carried : Prop := (Words64 → (∀ d v, IsData d v → places.image d ⦃ r => IsData r (image v) ⦄) ∧
    ∀ aimAt (count v i : Usize), (∀ p, aimAt = .Coordinates p → 1 ≤ p.val) → count.val < 2 ^ 44 → v.val < 2 ^ 16 → i.val < 2 ^ 44 →
      places.seat aimAt count v i ⦃ r => pairOf r = seat aimAt count.val v.val i.val ⦄) ∧
  Each fun B ρ => ρ ≠ .Huge → ∀ aimAt, (∀ x y g h a s into, Holds ρ x g → Holds ρ y h → IsScalar ρ a s →
      (∀ v < g.planes, ∀ i < g.count, (spot ρ aimAt g.count v i).1 < h.planes ∧ (spot ρ aimAt g.count v i).2 < h.count) → 1 ≤ g.count →
      places.carry B aimAt x y into a ⦃ x' y' => if into then x' = x ∧ Holds ρ y' (toWires ρ aimAt g h s) else
        y' = y ∧ Holds ρ x' (fromWires ρ aimAt g h s) ⦄) ∧
    (ρ ≠ .Q → ∀ t (a : Slice Element) y k, Valid t → AreElems ρ a.val y → y.length = t.slots.val * k → 1 ≤ k → k ≤ 256 →
      places.seats B t aimAt a ⦃ r => IsMat ρ r (seats t ρ aimAt y) ∧ r.high.val = [] ⦄)
/-- **Forms and derived wires.** After derive all vectors of the round stand, if those that are not derived stood before. -/
def Computed : Prop := (EachHeld fun H ρ => ρ ≠ .Huge → ∀ (d : Slice _) x f (count : Usize), AreData d.val x → Feeds ρ x f count.val →
    places.form H d f count ⦃ r => Holds ρ r (form ρ x f count.val) ⦄) ∧
  (Words64 → ∀ P (d : Slice _) x (r : Usize), Formed P → AreData d.val x →
    Filled P x (fun i => (nodeAt P i).ready.val ≤ r.val ∧ ¬ Derived (nodeAt P i).op) →
    places.derive P d r ⦃ d' => AreData d'.val (derive P x r.val) ∧ Filled P (derive P x r.val) fun i => (nodeAt P i).ready.val ≤ r.val ⦄)

end Refine.LargeEngine
