import Refine.LargeEngine.Statement.Base
import Rust.LargeEngineKeys.Types
/-! # Plans

What a finished program holds: sections 1 to 3, 5, 7 and 8 of specs/large-engine.md. A plan is public, so the specification reads it as the code
holds it. Formed lists the rules of shape that each plan of the builder keeps. They do not keep the words of two places apart. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
open Common (Bytes)

/-- A number as a word, and a list as a vector. -/
def word (n : ℕ) : Usize := ⟨.ofNat _ n⟩
def vec {α : Type} (l : List α) : alloc.vec.Vec α := if h : l.length ≤ Usize.max then .from l h else .new α
def snoc {α : Type} (v : alloc.vec.Vec α) (x : α) : alloc.vec.Vec α := vec (v.val ++ [x])
/-- a / b, rounded up. -/
def upTo (a b : ℕ) : ℕ := (a + b - 1) / b
def most (l : List ℕ) : ℕ := l.foldr max 0

/-! ## Vectors, places and pools -/
def noForm : Form := ⟨.new _, none, none⟩
def nodeAt (P : Plan) (w : ℕ) : Node := P.nodes.val.getD w ⟨.Bit, 1#usize, .Lanes, .Given, 0#usize⟩
def stepAt (P : Plan) (s : ℕ) : Step := P.steps.val.getD s ⟨0#usize, .Gate ⟨0#usize, 0#usize⟩, .Bit, 0#usize, noForm, 0#usize⟩
def poolAt (P : Plan) (k : ℕ) : Code × Usize := P.pools.val.getD k (.Gate .Bit, 0#usize)
/-- The lanes of a vector. -/
def countAt (P : Plan) (w : Wire) : ℕ := (nodeAt P w.val).count.val
def Single (s : Shape) : Prop := s = .OneLanes ∨ s = .OneWhole ∨ s = .OnePlain ∨ s = .OneTrace
def Laned' (s : Shape) : Prop := s = .Lanes ∨ s = .Equal
def Widens (t : To) : Prop := (∃ p, t = .Coordinates p) ∨ t = .Level
def wider : Ring → Option Ring | .Small => some .Wide | .Wide => some .Huge | _ => none
/-- The shapes of sources. -/
def Admits (slots : ℕ) (ρ : Ring) (s : Shape) : Prop := if ρ = .Huge then s = .Whole else match s with
  | .Level => False
  | .Plain | .OneTrace => ρ ≠ .Q
  | .Low k => ρ = .Q ∧ 1 ≤ k.val ∧ k.val ≤ slots
  | _ => True
/-- The codes that pools hold. -/
def CodeOk (slots : ℕ) : Code → Prop
  | .Source ρ s => Admits slots ρ s ∨ s = .Level ∧ (ρ = .Wide ∨ ρ = .Huge)
  | .Gate ρ | .Zero ρ true => ρ ≠ .Huge
  | .Zero ρ false | .Lift ρ => ρ = .Small ∨ ρ = .Wide
/-- The words lie in a pool of this code. -/
def Lies (P : Plan) (x : Words) (code : Code) (count : ℕ) : Prop :=
  x.pool.val < P.pools.val.length ∧ (poolAt P x.pool.val).1 = code ∧ x.at.val + count ≤ (poolAt P x.pool.val).2.val
/-- The drawn vectors of a pool, and their lanes. -/
def drawnOf (P : Plan) (k : ℕ) : List ℕ := (List.range P.nodes.val.length).filter fun i => ∃ x, (nodeAt P i).op = .Drawn x ∧ x.pool.val = k
def drawnLanes (P : Plan) (k : ℕ) : ℕ := ((drawnOf P k).map fun i => (nodeAt P i).count.val).sum
/-- The wires that a form reads, in order. -/
def formWires (f : Form) : List Wire :=
  f.products.val.flatMap (fun x => [x.1, x.2]) ++ f.linear.toList ++ f.star.toList.flatMap fun s => [s.x, s.s]
/-- Whether a place by values takes a form over this ring with count lanes, and the shape and count of its new wires. -/
def Takes (t : To) (ρ : Ring) (count : ℕ) : Prop := match t with
  | .Rows => ρ ≠ .Q ∧ 4 ∣ count
  | .Slots | .Packed => ρ ≠ .Q
  | .Coordinates p => (wider ρ).isSome ∧ (p.val = 1 ∨ p.val = 8) ∧ p.val ∣ count
  | .Level => (wider ρ).isSome ∧ 8 ∣ count
  | .Same s => s = .OnePlain ∨ s = .Equal
  | _ => True
def gives (t : To) (slots : ℕ) (ρ : Ring) (count : ℕ) : Shape × ℕ := match t with
  | .Rows => (.OneLanes, slots * lanes ρ * count / 4)
  | .Plain => (.OnePlain, slots * lanes ρ * count)
  | .Slots => (.OneLanes, slots * count)
  | .Equal => (.Equal, slots * lanes ρ * count)
  | .Same s => (s, count)
  | .Load => (.Equal, lanes ρ * count)
  | .Packed => (.Plain, 4 * count)
  | .Coordinates p => (.Whole, 4 * count / max p.val 1)
  | .Level => (.Level, count / 8)
/-- The ring of the new wires. -/
def heldIn (t : To) (ρ : Ring) : Ring := if Widens t then (wider ρ).getD ρ else ρ

/-! ## The layout of the check -/
structure Lay where
  width : ℕ
  stars : ℕ
  stay : ℕ
  each : ℕ
  blocks : List ℕ
def IsLift (s : Step) : Prop := ∃ m r f x z i, s.kind = .Lift m r f x z i
/-- The ring in which the form of a place lies. -/
def formRing (s : Step) : Ring := if IsLift s then .Bit else s.ring
/-- The products of a place in a ring. A lift has two in its own ring. -/
def productsIn (ρ : Ring) (s : Step) : ℕ :=
  (if ρ = formRing s then s.form.products.val.length else 0) + if IsLift s ∧ ρ = s.ring then 2 else 0
def groupsIn (ρ : Ring) (l : List Step) : ℕ := (l.map fun s => productsIn ρ s * upTo s.count.val (degreeOf ρ)).sum
def widthIn (ρ : Ring) (l : List Step) : ℕ := most (l.map fun s => if 0 < productsIn ρ s then min s.count.val (degreeOf ρ) else 0)
def starsIn (ρ : Ring) (l : List Step) : ℕ :=
  (l.map fun s => if ρ = formRing s then (s.form.star.map fun x => s.count.val * x.runs.val).getD 0 else 0).sum
/-- One round lowers each count above 2 in turn, if the product still reaches n. -/
def sweep (n : ℕ) (l : List ℕ) : List ℕ :=
  (List.range l.length).foldl (init := l) fun l i => if 2 < l[i]! ∧ n ≤ (l.modify i (· - 1)).prod then l.modify i (· - 1) else l
/-- The fewest levels of at most 8 blocks. After 6 L rounds no count moves. -/
def least (n : ℕ) : List ℕ := (sweep n)^[6 * Nat.clog 8 n] (List.replicate (Nat.clog 8 n) 8)
def layout (l : List Step) (ρ : Ring) : Lay :=
  let (groups, width, stars) := (groupsIn ρ l, widthIn ρ l, starsIn ρ l)
  let first := min 8 (max 3 (max groups stars + 1))
  if 1024 < upTo groups 8 * width then
    let each := upTo groups 64
    let second := max 2 (upTo groups (8 * each))
    ⟨width, stars, 2, each, first :: second :: least (upTo (1 + upTo stars first) second + each * width)⟩
  else ⟨width, stars, 1, upTo groups first, first :: least (1 + upTo stars first + upTo groups first * width)⟩
/-- The levels of the check, and the messages that a party sends. -/
def levels (P : Plan) : ℕ := most (P.tests.val.map fun T => (T.rows.map (·.blocks.val.length)).getD 0)
def rounds (P : Plan) : ℕ := P.last.val + 1 + levels P + 4
/-- The ring modulo 2^64 holds masks of a narrower place, no place of its own, and only whole wires or level wires that a place keeps. -/
def MasksOnly (P : Plan) : Prop := (∃ s ∈ P.steps.val, s.ring = .Small ∧ (nodeAt P s.out.val).ring = .Wide) ∧
  (∀ s ∈ P.steps.val, s.ring ≠ .Wide) ∧ ∀ n ∈ P.nodes.val, n.ring = .Wide → n.shape = .Whole ∨ n.shape = .Level ∧ ∃ s, n.op = .Kept s
/-- Holder j deals lane i of chosen wires with runs of this length. -/
def Deals (t : points.Terms) (run i j : ℕ) : Prop := (j + t.n.val - i / max run 1 * (t.f.val + 1) % t.n.val) % t.n.val ≤ t.f.val

/-! ## The rules of a plan -/
/-- The vector w has this ring, count and shape. -/
def Has (P : Plan) (w : Wire) (ρ : Ring) (count : ℕ) (s : Shape) : Prop :=
  w.val < P.nodes.val.length ∧ (nodeAt P w.val).ring = ρ ∧ countAt P w = count ∧ (nodeAt P w.val).shape = s
def IsRoot (P : Plan) (i : ℕ) : Prop := ∃ s, (nodeAt P i).op = .Root s
/-- The first vector that the check draws, or the count of all vectors. -/
def supplyOf (P : Plan) : ℕ := (P.tests.val.head?.map fun T => ((T.rows.map (·.x0)).getD T.form).val).getD P.nodes.val.length
/-- A caller may read the vector w. It stands before those of the check, and is neither a root nor the vector before one. -/
def Open (P : Plan) (w : Wire) : Prop := w.val < P.nodes.val.length ∧ w.val < supplyOf P ∧ ¬ IsRoot P w.val ∧ ¬ IsRoot P (w.val + 1)
/-- The vector w comes before vector i, and stands when i does. -/
def Before (P : Plan) (w : Wire) (i : ℕ) : Prop := w.val < i ∧ (nodeAt P w.val).ready.val ≤ (nodeAt P i).ready.val
/-- A factor or constant. -/
def Factor (ρ : Ring) (a : U64) : Prop := ρ = .Q → a.val < q
/-- The rules of vector i. -/
def NodeOk (P : Plan) (i : ℕ) : Prop := let n := nodeAt P i
  1 ≤ n.count.val ∧ n.ready.val ≤ P.last.val ∧ (Admits P.terms.slots.val n.ring n.shape ∨ n.shape = .Level ∧ n.ring ≠ .Bit ∧ n.ring ≠ .Q) ∧
  match n.op with
  | .Drawn x => n.ready.val = 1 ∧ n.shape ≠ .Level ∧
      (Lies P x (.Source n.ring n.shape) n.count.val ∨ n.shape = .Lanes ∧ Lies P x (.Lift n.ring) n.count.val)
  | .Given => n.ready.val = 0 ∧ n.ring ≠ .Huge ∧ n.shape ≠ .Level
  | .Chosen run => n.ready.val = 1 ∧ n.ring ≠ .Huge ∧ Laned' n.shape ∧ 1 ≤ run.val ∧ 2 ≤ P.terms.slots.val
  | .Kept s => s.val < P.steps.val.length ∧ (stepAt P s.val).out.val = i ∧ ¬ IsLift (stepAt P s.val)
  | .Root s => s.val < P.steps.val.length ∧ (stepAt P s.val).out.val = i ∧ IsLift (stepAt P s.val)
  | .Iota s => s.val < P.steps.val.length ∧ ∃ m r f x z w, (stepAt P s.val).kind = .Lift m r f x z w ∧ w.val = i
  | .Sum l a => l.val ≠ [] ∧ Laned' n.shape ∧ Factor n.ring a ∧ ∀ x ∈ l.val, Before P x.1 i ∧ Factor n.ring x.2 ∧
      ∃ s, Laned' s ∧ (n.shape = .Equal → s = .Equal) ∧ Has P x.1 n.ring n.count.val s
  | .Parity w => Before P w i ∧ n.ring = .Bit ∧ n.shape = .Lanes ∧ ∃ ρ, (ρ = .Small ∨ ρ = .Wide) ∧ Has P w ρ n.count.val .Lanes
  | .Cast w => Before P w i ∧ (n.shape = .Whole ∨ n.shape = .Level) ∧ ∃ ρ, wider n.ring = some ρ ∧ Has P w ρ n.count.val n.shape
  | .Part w a => Before P w i ∧ a.val + n.count.val ≤ countAt P w ∧ Has P w n.ring (countAt P w) n.shape
  | .Join l => l.val ≠ [] ∧ n.count.val = (l.val.map (countAt P)).sum ∧ ∀ w ∈ l.val, Before P w i ∧ Has P w n.ring (countAt P w) n.shape
  | .Pick w l => Before P w i ∧ Laned' n.shape ∧ Has P w n.ring (countAt P w) n.shape ∧ l.val.length = n.count.val ∧
      ∀ x ∈ l.val, x.1.val < countAt P w
/-- A form over ρ with count lanes, whose wires stand before this round and have equal slots if the place asks it. -/
structure FormOk (P : Plan) (f : Form) (ρ : Ring) (count round : ℕ) (equal : Prop) : Prop where
  some : formWires f ≠ []
  wires : ∀ w ∈ formWires f, (nodeAt P w.val).ready.val < round ∧ ∃ s, (s = .Equal ∨ s = .Lanes ∧ ¬ equal) ∧ Has P w ρ (countAt P w) s
  plain : f.star = none → ∀ w ∈ formWires f, countAt P w = count
  star : ∀ x ∈ f.star, f.products.val = [] ∧ f.linear = none ∧ ρ ≠ .Q ∧ (x.period.val = 128 ∨ x.period.val = 256) ∧ 1 ≤ x.runs.val ∧
    x.period.val * x.runs.val ∣ countAt P x.x ∧ (countAt P x.s = x.period.val * x.runs.val ∨ countAt P x.s = countAt P x.x) ∧
    count * x.runs.val = countAt P x.x
/-- The vector w is made by place number s in its round. -/
def Made (P : Plan) (w : Wire) (op : Usize → Op) (s : ℕ) : Prop :=
  (∃ a : Usize, a.val = s ∧ (nodeAt P w.val).op = op a) ∧ (nodeAt P w.val).ready = (stepAt P s).round
/-- Words that a place reads after Deal. Their pool holds them beside its drawn vectors. -/
def Spare (P : Plan) (x : Words) (code : Code) (count : ℕ) : Prop :=
  Lies P x code count ∧ drawnLanes P x.pool.val + count ≤ (poolAt P x.pool.val).2.val
/-- The rules of place number i. -/
def StepOk (P : Plan) (i : ℕ) : Prop := let s := stepAt P i
  2 ≤ s.round.val ∧ s.round.val ≤ P.last.val ∧ 1 ≤ s.count.val ∧ s.ring ≠ .Huge ∧
  match s.kind with
  | .Gate x => FormOk P s.form s.ring s.count.val s.round.val False ∧ s.form.star = none ∧ Has P s.out s.ring s.count.val .Lanes ∧
      Made P s.out .Kept i ∧ Spare P x (if P.values then .Source s.ring .Lanes else .Gate s.ring) s.count.val
  | .Lift m rho formed x zero iota => (s.ring = .Small ∨ s.ring = .Wide) ∧ 1 ≤ m.val ∧ m.val ≤ bitsOf s.ring ∧
      (if formed then FormOk P s.form .Bit s.count.val s.round.val False ∧ s.form.star = none else s.form = noForm) ∧
      Has P rho s.ring s.count.val .Lanes ∧ (nodeAt P rho.val).op = .Drawn x ∧
      Lies P x (if formed ∧ ¬ P.values then .Lift s.ring else .Source s.ring .Lanes) s.count.val ∧
      (zero = none ↔ P.values) ∧ (∀ z ∈ zero, Spare P z (.Zero s.ring false) s.count.val) ∧
      Has P s.out s.ring s.count.val .Lanes ∧ Made P s.out .Root i ∧ Has P iota s.ring s.count.val .Lanes ∧ Made P iota .Iota i
  | .Values t x => let y := gives t P.terms.slots.val s.ring s.count.val
      Takes t s.ring s.count.val ∧ Has P s.out (heldIn t s.ring) y.2 y.1 ∧ Made P s.out .Kept i ∧
      Spare P x (.Source (heldIn t s.ring) y.1) y.2 ∧
      (Widens t → s.out.val + 1 < P.nodes.val.length ∧ (nodeAt P (s.out.val + 1)).op = .Cast s.out ∧ (nodeAt P (s.out.val + 1)).ring = s.ring) ∧
      if t = .Load ∨ t = .Level then s.form.products.val = [] ∧ s.form.star = none ∧ ∃ w, s.form.linear = some w ∧
        (nodeAt P w.val).ready.val < s.round.val ∧ Has P w s.ring s.count.val (if s.ring = .Q ∨ t = .Level then .OnePlain else .OneLanes)
      else FormOk P s.form s.ring s.count.val s.round.val (∃ a, t = .Same a)
/-- A source of the check. -/
def Sourced (P : Plan) (w : Wire) (ρ : Ring) (count : ℕ) (s : Shape) : Prop := Has P w ρ count s ∧ ∃ x, (nodeAt P w.val).op = .Drawn x
/-- What the check draws for a ring. -/
def TestOk (P : Plan) (T : Test) : Prop := let (ρ, n) := (T.ring, degreeOf T.ring); let whole := n / coords ρ
  Sourced P T.form ρ whole .Whole ∧ match T.rows with
  | none => ρ = .Huge ∨ ρ = .Wide ∧ MasksOnly P
  | some R => ρ ≠ .Huge ∧ ¬ (ρ = .Wide ∧ MasksOnly P) ∧ nats R.blocks.val = (layout P.steps.val ρ).blocks ∧
      Sourced P R.x0 ρ n .Whole ∧ Sourced P R.y0 ρ n .Whole ∧
      List.Forall₂ (fun w b => Sourced P w ρ (whole * upTo (2 * b - 2) P.terms.slots.val) .Whole) R.masks.val (nats R.blocks.val) ∧
      Sourced P R.beta ρ n .Equal ∧ Sourced P R.last ρ whole .OneWhole ∧ Spare P R.cover (.Zero ρ true) n
/-- The length of the list that a vector names. -/
def named : Op → ℕ | .Sum l _ => l.val.length | .Join l => l.val.length | _ => 0
/-- The lanes that the star of a form with count lanes reads. -/
def starred (f : Form) (count : ℕ) : ℕ := (f.star.map fun x => count * x.runs.val).getD 0
/-- A bound on all counts, lengths and rounds of a plan. -/
def mass (P : Plan) : ℕ := (P.nodes.val.map fun n => n.count.val + named n.op + 1).sum + (P.pools.val.map fun x => x.2.val + 1).sum +
  (P.steps.val.map fun s => (s.form.products.val.length + 2) * (s.count.val + 1) + starred s.form s.count.val).sum + P.last.val
/-- The rules of vectors, places and pools, which a program keeps while it is not refused. -/
structure Shaped (P : Plan) : Prop where
  terms : Valid P.terms
  last : 2 ≤ P.last.val
  nodes : ∀ i < P.nodes.val.length, NodeOk P i
  steps : ∀ i < P.steps.val.length, StepOk P i
  pools : (P.pools.val.map (·.1)).Nodup ∧ ∀ k < P.pools.val.length, CodeOk P.terms.slots.val (poolAt P k).1 ∧ 1 ≤ (poolAt P k).2.val ∧
    drawnLanes P k ≤ (poolAt P k).2.val ∧ ∀ ρ, (poolAt P k).1 = .Lift ρ → drawnLanes P k = (poolAt P k).2.val
/-- **The rules of a finished plan.** Each ring in use has one test, in the order of the rings. -/
structure Formed (P : Plan) : Prop extends Shaped P where
  mass : mass P < 2 ^ 35
  some : P.steps.val ≠ []
  tests : ∀ T ∈ P.tests.val, TestOk P T
  rings : P.tests.val.map (·.ring) = [Ring.Bit, .Small, .Wide, .Q, .Huge].filter fun ρ => ∃ n ∈ P.nodes.val, n.ring = ρ

/-! ## The digest -/
def eights (l : List ℕ) : Bytes := l.flatMap (le 8)
def shapeNumber : Shape → ℕ
  | .Lanes => 0 | .Whole => 1 | .Equal => 2 | .OneLanes => 3 | .OneWhole => 4 | .OnePlain => 5 | .OneTrace => 6 | .Low k => 7 + k.val
  | .Plain => 300 | .Level => 301
def nodeNumbers (n : Node) : List ℕ := [numberOf n.ring, n.count.val, shapeNumber n.shape] ++ match n.op with
  | .Drawn x => [0, x.pool.val] | .Given => [1] | .Chosen r => [2, r.val] | .Kept s => [3, s.val] | .Root s => [4, s.val]
  | .Iota s => [5, s.val] | .Parity w => [6, w.val] | .Cast w => [11, w.val] | .Part w a => [7, w.val, a.val]
  | .Sum l a => [8, l.val.length, a.val] ++ l.val.flatMap fun x => [x.1.val, x.2.val]
  | .Join l => [9, l.val.length] ++ nats l.val
  | .Pick w l => [10, w.val] ++ l.val.map fun x => 2 * x.1.val + x.2.toNat
def toNumber : To → ℕ
  | .Rows => 0 | .Plain => 1 | .Slots => 2 | .Equal => 3 | .Same _ => 4 | .Load => 5 | .Packed => 6 | .Level => 7 | .Coordinates p => 8 + p.val
def stepNumbers (s : Step) : List ℕ :=
  (match s.kind with | .Gate _ => [0, 0] | .Lift m _ formed .. => [1 + formed.toNat, m.val] | .Values t _ => [3, toNumber t]) ++
  [s.form.products.val.length] ++ s.form.products.val.flatMap (fun x => [x.1.val, x.2.val]) ++ [(s.form.linear.map (·.val + 1)).getD 0] ++
  (s.form.star.map fun x => [x.period.val, x.runs.val, x.x.val, x.s.val]).getD [0]
def planDigest (P : Plan) : Bytes := digest "large-engine/plan" (termBytes P.terms ++
  eights ([P.groups.toNat + 2 * P.values.toNat, P.nodes.val.length] ++ P.nodes.val.flatMap nodeNumbers ++ P.steps.val.flatMap stepNumbers))

end Refine.LargeEngine
