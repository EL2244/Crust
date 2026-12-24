import Refine.LargeEngine.Statement.Ring
import Refine.LargeEngine.Statement.Plan
import Rust.LargeEngineCheck.Types
/-! # The rows of the check

The paragraphs on rows and weights in section 5 of specs/large-engine.md, with the rows that sections 7 and 8 add. The points of a party stand in a list, one entry for each vector. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
open large_engine.check.rows (Read)

/-- The points of vector w. -/
def gridAt (pts : List Vector) (w : ℕ) : Grid := (pts.getD w none).grid
/-- The vector v has this ring, and planes and lanes in these numbers. -/
def Sized (v : Vector) (ρ : Ring) (planes count : ℕ) : Prop := ∃ g, v = some (ρ, g) ∧ g.planes = planes ∧ g.count = count
/-- All points stand. -/
def Stands (P : Plan) (pts : List Vector) : Prop := pts.length = P.nodes.val.length ∧
  ∀ i < pts.length, Sized (pts.getD i none) (nodeAt P i).ring (coords (nodeAt P i).ring) (nodeAt P i).count.val

/-! ## Ways to read slots -/
section
variable (ρ : Ring) (val : ℕ → Chk ρ) (slots s : ℕ)
/-- Tr(z^i), in the check ring. -/
def traceIn (i : ℕ) : Chk ρ := (traceAt ρ i 1 : ℤ)
/-- The equations of a domain in slot s, each under the weight of its coordinate. -/
def domainAt (shape : Shape) (c : ℕ) : Chk ρ := let w := coords ρ
  let lanes' := ∑ k ∈ range w, val (w * s + k) *
    ((if k = c then 1 else 0) - ∑ b ∈ range (lanes ρ), coord ρ (laneIn ρ b) k * laneOut ρ b c : ℤ)
  let upper := if c = 0 then 0 else val (w * s + c)
  match shape with
  | .Plain => upper
  | .Level => if s = 0 then -∑ k ∈ Ico 1 slots, val (w * k + c) else val (w * s + c)
  | .OneTrace => if s = 0 then val 0 * traceIn ρ c else 0
  | .Low k => if k.val ≤ s ∧ c = 0 then val s else 0
  | .Lanes => lanes'
  | .OneLanes => if s = 0 then lanes' else 0
  | .Equal => if s ≠ 0 then val (w * s + c) else if c = 0 then -∑ k ∈ Ico 1 slots, val (w * k) else val c
  | .OnePlain => if s = 0 then upper else 0
  | _ => 0
/-- The functional of a way to read slot s, by its values on the coordinates. -/
def functional (r : Read) (c : ℕ) : Chk ρ := match r with
  | .Out => ∑ b ∈ range (lanes ρ), val (lanes ρ * s + b) * laneOut ρ b c
  | .Lane b => if s = 0 then laneOut ρ b.val c else 0
  | .Seat b none => val (4 * s + b.val) * laneOut ρ 0 c
  | .Seat b (some i) => val (4 * s + b.val) * traceIn ρ (i.val + c)
  | .First i => if s = 0 then traceIn ρ (i.val + c) else 0
  | .Off shape => domainAt ρ val slots s shape c
  | .Unit => traceIn ρ c
end
/-- The ways to read that rows name. -/
def ReadOk (ρ : Ring) : Read → Prop
  | .Lane b => b.val < lanes ρ
  | .Seat b i => ρ ≠ .Q ∧ b.val < 4 ∧ ∀ x ∈ i, x.val < 8
  | .First i => ρ ≠ .Q ∧ i.val < 8
  | .Off s => (∀ k, s = .Low k → ρ = .Q ∧ k.val ≤ 256) ∧ (ρ = .Q → s ≠ .Lanes ∧ s ≠ .OneLanes ∧ s ≠ .OneTrace)
  | _ => True

/-! ## Rows -/
/-- Weighted products of groups of points, weighted sets of stars, and linear terms with their ways to read. -/
structure Rowed (ρ : Ring) where
  groups : List (Grid × Grid × Chk ρ) := []
  sets : List (Star × ℕ × Chk ρ) := []
  terms : List (Read × Ten ρ) := []
instance (ρ : Ring) : Append (Rowed ρ) := ⟨fun a b => ⟨a.groups ++ b.groups, a.sets ++ b.sets, a.terms ++ b.terms⟩⟩
def Rowed.all {ρ : Ring} (l : List (Rowed ρ)) : Rowed ρ := l.foldr (· ++ ·) {}
/-- A step that reads a stream of weights. -/
abbrev Coins := StateT Source Option

section
variable (ρ : Ring)
/-- count weights in turn, and one weight for each run of chunk lanes. -/
def draws (count : ℕ) : Coins (List (Chk ρ)) := (List.range count).mapM fun _ => drawChk ρ
def family (count chunk : ℕ) : Coins (List (Chk ρ)) := draws ρ (upTo count chunk)
variable {ρ}
/-- What f gives on each run, from its first lane, its length and its weight. -/
def runs {α : Type} (count chunk : ℕ) (fam : List (Chk ρ)) (f : ℕ → ℕ → Chk ρ → List α) : List α :=
  fam.zipIdx.flatMap fun x => f (chunk * x.2) (min chunk (count - chunk * x.2)) x.1
def linearRows (r : Read) (x : Grid) (fam : List (Chk ρ)) : Rowed ρ :=
  { terms := runs x.count (degreeOf ρ) fam fun a len y => [(r, y • tensor ρ (x.part a len))] }
def productRows (width : ℕ) (x y : Grid) (fam : List (Chk ρ)) : Rowed ρ :=
  { groups := runs x.count (degreeOf ρ) fam fun a len z => [(spaced x a len 0 1 width, spaced y a len 0 1 width, z)] }
def formRows (pts : List Vector) (width : ℕ) (f : Form) (fam : List (Chk ρ)) : Rowed ρ :=
  .all (f.products.val.map fun x => productRows width (gridAt pts x.1.val) (gridAt pts x.2.val) fam) ++
  .all (f.linear.toList.map fun w => linearRows .Out (gridAt pts w.val) fam) ++
  { sets := f.star.toList.flatMap fun x => fam.zipIdx.map fun y => (x, y.2, y.1) }
/-- a x + b y + k. -/
def combined (a : ℤ) (x : Grid) (b : ℤ) (y : Grid) (k : ℤ) : Grid :=
  { x with val := fun c i => a * x.val c i + b * y.val c i + if c = 0 then k else 0 }
/-- The parts of value v of a place with count lanes, on len lanes from lane a on, each with the lane that holds it. -/
def keptParts (t : To) (x : Grid) (count v a len : ℕ) : List (ℕ × Grid) := match t with
  | .Rows => (List.range 4).map fun b => (b, spaced x ((v * count + a) / 4) (len / 4) b 4 len)
  | .Same _ => [(0, x.part a len)]
  | .Slots => [(v % 4, x.part (v / 4 * count + a) len)]
  | _ => [(0, x.part (v * count + a) len)]
/-- Minus the new wires x of a place by values, and plus the wires that it loads. -/
def valueRows (val : ℕ → Chk ρ) (slots : ℕ) (t : To) (count chunk : ℕ) (x : Grid) (loaded : Option Grid) (fam : List (Chk ρ)) : Rowed ρ :=
  { terms := runs count chunk fam fun a len y => (List.range ((if t = .Load then 1 else slots) * lanes ρ)).flatMap fun v =>
      (keptParts t x count v a len).map (fun p => (.Lane (word p.1), -(y * val v) • tensor ρ p.2)) ++
      loaded.toList.map fun z => (.Lane (word v), (y * val v) • tensor ρ (z.part a len)) }
/-- The same for a place that keeps values in their slots, with per values to a slot of a wire. -/
def seatRows (t : To) (count chunk : ℕ) (x : Grid) (loaded : Option Grid) (fam : List (Chk ρ)) : Rowed ρ :=
  let per := match t with | .Coordinates p => p.val | .Level => 8 | _ => 1
  { terms := runs count chunk fam fun a len y => ((List.range (if loaded.isSome then per else 4 * per)).map fun k =>
      (if loaded.isSome then .First (word (k % per)) else .Seat (word (k / per)) (if Widens t then some (word (k % per)) else none),
        -y • tensor ρ (spaced x ((k / per * count + a) / per) (len / per) (k % per) per len))) ++
      loaded.toList.map fun z => (.Lane (word 0), y • tensor ρ (z.part a len)) }
variable (ρ)
/-- The rows of a place in the ring ρ. A lift has two families in its own ring and one over bits. -/
def placeRows (pts : List Vector) (val : ℕ → Chk ρ) (slots width : ℕ) (s : Step) : Coins (Rowed ρ) :=
  let (n, count, out) := (degreeOf ρ, s.count.val, gridAt pts s.out.val)
  match s.kind with
  | .Lift m rho formed _ _ iota =>
    let (rho, iota, p) := (gridAt pts rho.val, gridAt pts iota.val, (2 : ℤ) ^ (bitsOf ρ - m.val))
    if ρ = s.ring then do
      let a ← family ρ count n
      let b ← family ρ count n
      pure (productRows width (combined p out (-p) rho 0) (combined 1 out 1 rho 1) a ++
        productRows width (combined p iota 0 iota 0) (combined 2 out 0 out 1) b ++ linearRows .Out (combined 0 out 0 out p) b)
    else if ρ = .Bit then do
      let a ← family ρ count n
      pure (formRows pts width s.form a ++ linearRows .Out (combined 1 out formed.toNat rho 0) a)
    else pure {}
  | .Gate _ => if ρ = s.ring then do
      let a ← family ρ count n
      pure (formRows pts width s.form a ++ linearRows .Out (combined (-1) out 0 out 0) a)
    else pure {}
  | .Values t _ => if ρ = s.ring then do
      let chunk := (s.form.star.map (·.period.val)).getD n
      let a ← family ρ count chunk
      let new := gridAt pts (s.out.val + if Widens t then 1 else 0)
      let loaded := if t = .Load ∨ t = .Level then s.form.linear.map fun w => gridAt pts w.val else none
      pure ((if loaded.isSome then {} else formRows pts width s.form a) ++
        if t = .Packed ∨ Widens t then seatRows t count chunk new loaded a else valueRows val slots t count chunk new loaded a)
    else pure {}
/-- The points of a vector came with a slice. -/
def Sliced : Op → Prop | .Drawn _ | .Chosen _ | .Kept _ | .Root _ | .Iota _ => True | _ => False
/-- The vector has rows of its domain in ρ. -/
def Bound (n : Node) : Prop := n.ring = ρ ∧ (if n.shape = .Level then ∃ w, n.op = .Cast w else Sliced n.op) ∧
  ¬ (n.shape = .Whole ∨ n.shape = .OneWhole ∨ ρ = .Q ∧ (n.shape = .Lanes ∨ n.shape = .OneLanes ∨ n.shape = .OnePlain))
def domainRows (P : Plan) (pts : List Vector) (i : ℕ) : Coins (Rowed ρ) :=
  if Bound ρ (nodeAt P i) then linearRows (.Off (nodeAt P i).shape) (gridAt pts i) <$> family ρ (nodeAt P i).count.val (degreeOf ρ) else pure {}
/-- The weights of the coordinates of all slots, and then the rows of all places and of all domains. -/
def rowsOf (P : Plan) (pts : List Vector) : Coins (List (Chk ρ) × Rowed ρ) := do
  let val ← draws ρ (P.terms.slots.val * coords ρ)
  let a ← P.steps.val.mapM (placeRows ρ pts (val.getD · 0) P.terms.slots.val (layout P.steps.val ρ).width)
  let b ← (List.range P.nodes.val.length).mapM (domainRows ρ P pts)
  pure (val, .all (a ++ b))
end

end Refine.LargeEngine
