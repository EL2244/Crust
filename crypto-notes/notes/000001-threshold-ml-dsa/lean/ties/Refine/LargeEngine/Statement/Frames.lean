import Refine.LargeEngine.Statement.Plan
import Rust.LargeEngineSupply.Funs
/-! # Frames and the word of a frame

The paragraphs on shapes and frames in sections 2 and 8 of specs/large-engine.md. A kind says what a polynomial is: a wire, a wire with given values in
its slots, a zero cover or the wire of a gate. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Common (Bytes)

/-! ## Unknowns -/
/-- The table in applied to out(y): the sum over lanes b of out_b(y) times lane b of in. -/
def aim (ρ : Ring) (y : Pt ρ) : Pt ρ := ∑ b ∈ range (lanes ρ), (outAt ρ b y : Pt ρ) * laneIn ρ b
/-- Tr z^c / Tr z^5. -/
def traceRatio (ρ : Ring) (c : ℕ) : Pt ρ :=
  AdjoinRoot.of _ ((traceAt ρ c 1 : ZMod (pub ρ)) * Ring.inverse (traceAt ρ 5 1 : ZMod (pub ρ)))
/-- The slots of a polynomial. -/
def slotsOf (t : Terms) : Kind → ℕ
  | .Wire s | .Aimed s => if Single s then 1 else t.slots.val
  | _ => t.slots.val
/-- The unknowns of one slot. -/
def basis (ρ : Ring) : Kind → List (Pt ρ)
  | .Wire .Lanes | .Wire .OneLanes | .Aimed .Lanes | .Aimed .OneLanes => (List.range (lanes ρ)).map (laneIn ρ)
  | .Wire .OneTrace => ((List.range (coords ρ)).filter (· ≠ 5)).map fun c => zed ρ ^ c - traceRatio ρ c * zed ρ ^ 5
  | .Wire .Whole | .Wire .OneWhole => (List.range (coords ρ)).map (zed ρ ^ ·)
  | .Zero false => if ρ = .Q then [] else [1, 2, 4, 5].map fun c => zed ρ ^ c - aim ρ (zed ρ ^ c)
  | .Zero true | .Gate => []
  | _ => [1]
/-- The slots that an unknown enters, with its elements there. -/
abbrev Unknown (ρ : Ring) := List (ℕ × Pt ρ)
/-- All unknowns. At a gate they are the coordinates of the cover at the dealer, whose weights at the slots are last. -/
def unknowns (t : Terms) (ρ : Ring) (κ : Kind) (last : List (Pt ρ)) : List (Unknown ρ) :=
  let each (y : ℕ → Pt ρ) : Unknown ρ := (List.range t.slots.val).map fun s => (s, y s)
  match κ with
  | .Gate => (List.range (coords ρ)).map fun c => each fun s => aim ρ (last.getD s 0 * zed ρ ^ c)
  | .Wire .Equal => [each fun _ => 1]
  | .Wire .Level => (List.range (coords ρ)).map fun c => each fun _ => zed ρ ^ c
  | .Wire (.Low k) => (List.range k.val).map fun s => [(s, 1)]
  | .Aimed _ => []
  | κ => (List.range (slotsOf t κ)).flatMap fun s => (basis ρ κ).map fun e => [(s, e)]
/-- The kinds that a batch uses in a ring. -/
def InUse (t : Terms) (ρ : Ring) : Kind → Prop
  | .Wire s | .Aimed s => CodeOk t.slots.val (.Source ρ s)
  | _ => ρ ≠ .Huge

/-! ## Weights over all holders -/
def pointsOf (t : Terms) (ρ : Ring) : List (Pt ρ) := (List.range t.n.val).map (pointAt t ρ)
def slotsAt (ρ : Ring) (k : ℕ) : List (Pt ρ) := (List.range k).map (slotAt ρ)
/-- The weights of holder j at the slots, and those of all holders, by slot and then by holder. -/
def weightsOf (t : Terms) (ρ : Ring) (j : ℕ) : List (Pt ρ) := (slotsAt ρ t.slots.val).map fun x => weightAt (pointsOf t ρ) x j
def allWeights (t : Terms) (ρ : Ring) : List (Pt ρ) := weightTable (pointsOf t ρ) (slotsAt ρ t.slots.val)
/-- Row λ s + b gives out_b of the weighted points at slot s. -/
def reader (t : Terms) (ρ : Ring) (y : List (Pt ρ)) : Mat :=
  let all := expand ρ y (y.length / t.slots.val)
  ⟨t.slots.val * lanes ρ, all.cols, fun v k => ∑ c ∈ range (coords ρ), laneOut ρ (v % lanes ρ) c * all.val (v / lanes ρ * coords ρ + c) k⟩

/-! ## Frames -/
/-- The ring modulo 2 or q. -/
def primeOf : Ring → Ring | .Q => .Q | _ => .Bit
/-- Goes through l and takes an item if its row is independent of those taken, modulo p, until d are taken. -/
def independentOf {α : Type} (p d : ℕ) (row : α → ℕ → ℤ) (l : List α) : List α :=
  let v (x : α) : Fin d → ZMod p := fun u => row x u
  l.foldl (init := []) fun taken x =>
    if taken.length < d ∧ v x ∉ Submodule.span (ZMod p) (v '' {y | y ∈ taken}) then taken ++ [x] else taken
/-- One plane with the values f, as a text holds it. -/
def planeText (ρ : Ring) (count : ℕ) (f : ℕ → ℤ) : Bits := Grid.text ρ (bitsOf ρ) ⟨1, count, fun _ => f⟩

/-- A polynomial and the start from which holders stand in a circle. -/
structure Frame where
  t : Terms
  κ : Kind
  start : ℕ

namespace Frame
variable (F : Frame) (ρ : Ring)
/-- The free holders, the others, and the holder at a place of the circle. -/
def free : ℕ := match F.κ with | .Zero _ => F.t.n.val - F.t.slots.val | _ => F.t.f.val
def others : ℕ := F.t.n.val - F.free
def holder (place : ℕ) : ℕ := (F.start + place) % F.t.n.val
/-- The slots and the free points fix the polynomial. -/
def nodes : List (Pt ρ) := slotsAt ρ (slotsOf F.t F.κ) ++ (List.range F.free).map fun i => pointAt F.t ρ (F.holder i)
/-- The weight of node i at the other holder with rank r. -/
def weight (r i : ℕ) : Pt ρ := weightAt (F.nodes ρ) (pointAt F.t ρ (F.holder (F.free + r))) i
def last : List (Pt ρ) := if F.κ = .Gate then weightsOf F.t ρ (F.holder (F.t.n.val - 1)) else []
def unknown : List (Unknown ρ) := unknowns F.t ρ F.κ (F.last ρ)
/-- What given values put into the slots. -/
def given : List (Unknown ρ) := match F.κ with
  | .Aimed s => unknowns F.t ρ (.Wire s) []
  | .Gate | .Zero false => unknowns F.t ρ (.Wire .Lanes) []
  | _ => []
/-- The columns of the others on the polynomials with these slots and zeros at the free holders. Column r w + c is coordinate c of rank r. -/
def onColumns (l : List (Unknown ρ)) : Mat := ⟨F.others * coords ρ, l.length, fun k u =>
  coord ρ ((l.getD u []).map fun x => F.weight ρ (k / coords ρ) x.1 * x.2).sum (k % coords ρ)⟩
/-- The same from the free points, with zeros in the slots. -/
def fromFree : Mat :=
  expand ρ ((List.range F.others).flatMap fun r => (List.range F.free).map fun i => F.weight ρ r (slotsOf F.t F.κ + i)) F.free
/-- The columns of the cover of a gate at the last holder. -/
def Cover (r : ℕ) : Prop := F.κ = .Gate ∧ r + 1 = F.others
/-- The row of a column on the unknowns. -/
def row (x : ℕ × ℕ) (u : ℕ) : ℤ :=
  if F.Cover x.1 then if u = x.2 then 1 else 0 else (F.onColumns ρ (F.unknown ρ)).val (x.1 * coords ρ + x.2) u
def columns : List (ℕ × ℕ) := (List.range F.others).flatMap fun r => (List.range (coords ρ)).map fun c => (r, c)
/-- The extra columns, and the left ones. -/
def extra : List (ℕ × ℕ) := independentOf (size (primeOf ρ)) (F.unknown (primeOf ρ)).length (F.row (primeOf ρ)) (F.columns ρ)
def Left (k : ℕ) : Prop := (k / coords ρ, k % coords ρ) ∉ F.extra ρ
def square : Mat := ⟨(F.extra ρ).length, (F.extra ρ).length, fun i => F.row ρ ((F.extra ρ).getD i (0, 0))⟩
/-- The plane of column k among those of all holders. -/
def plane (k : ℕ) : ℕ := F.holder (F.free + k / coords ρ) * coords ρ + k % coords ρ
/-- The left columns of all others but the last. -/
def listed : List ℕ := (List.range ((F.others - 1) * coords ρ)).filter fun k => F.Left ρ k
/-- **The word that meets x** on the free points and the extra columns and has these values, on the columns of the others, with its
unknowns. A missing x leaves the free points and the unknowns zero. -/
def complete (x values : Option Grid) (count : ℕ) : Grid × Grid :=
  let w := coords ρ
  let zero := Grid.zero (F.others * w) count
  let fixed := (values.map fun v => (F.onColumns ρ (F.given ρ)).apply v zero).getD zero
  let word := (x.map fun x => (F.fromFree ρ).apply ⟨F.free * w, count, fun k => x.val (F.holder (k / w) * w + k % w)⟩ fixed).getD fixed
  let gap : Grid := ⟨(F.extra ρ).length, count, fun i l => let y := (F.extra ρ).getD i (0, 0)
    (x.map fun x => x.val (F.plane ρ (y.1 * w + y.2)) l - if F.Cover y.1 then 0 else word.val (y.1 * w + y.2) l).getD 0⟩
  let solved := ((F.square ρ).inverse (pub ρ)).times gap
  ((F.onColumns ρ (F.unknown ρ)).apply solved word, solved)
/-- The sizes of what complete reads. -/
def Feeds (x values : Option Grid) (count : ℕ) : Prop := count < 2 ^ 44 ∧ (∀ g ∈ x, g.planes = F.t.n.val * coords ρ ∧ g.count = count) ∧
  ∀ g ∈ values, g.planes = (F.given ρ).length ∧ g.count = count
/-- **The extra columns fix the unknowns.** For whole wires, and for two or more unknowns modulo q, they are the first columns. -/
structure Informed : Prop where
  length : (F.extra ρ).length = (F.unknown ρ).length
  unit : IsUnit ((F.square ρ).modulo (pub ρ))
  first : F.κ = .Wire .Whole ∨ F.κ = .Wire .OneWhole ∨ ρ = .Q ∧ 2 ≤ (F.unknown ρ).length →
    F.extra ρ = (F.columns ρ).take (F.unknown ρ).length
/-- Valid terms, a kind in use and a start in the circle. -/
def Ok : Prop := Valid F.t ∧ InUse F.t ρ F.κ ∧ F.start < F.t.n.val
end Frame

/-! ## Readings -/
def pairOf (x : Usize × Usize) : ℕ × ℕ := (x.1.val, x.2.val)
def AreUnknowns (ρ : Ring) (l : List (alloc.vec.Vec (Usize × Element))) (u : List (Unknown ρ)) : Prop :=
  List.Forall₂ (fun a b => List.Forall₂ (fun x y => x.1.val = y.1 ∧ IsElem ρ x.2 y.2) a.val b) l u
structure IsFrame (ρ : Ring) (x : supply.Frame) (F : Frame) : Prop where
  head : x.kind = F.κ ∧ x.start.val = F.start ∧ x.free.val = F.free
  extra : x.extra.val.map pairOf = F.extra ρ
  length : x.left.val.length = F.others
  left : ∀ r < F.others, ∀ c < 8, ((nats x.left.val)[r]!.testBit c ↔ c < coords ρ ∧ F.Left ρ (r * coords ρ + c))
structure IsFit (ρ : Ring) (x : supply.Fit) (F : Frame) : Prop where
  frame : IsFrame ρ x.frame F
  free : IsMat ρ x.from_free (F.fromFree ρ)
  values : IsMat ρ x.from_values (F.onColumns ρ (F.given ρ))
  unknowns : IsMat ρ x.from_unknowns (F.onColumns ρ (F.unknown ρ))
  solve : IsMat ρ x.solve ((F.square ρ).inverse (pub ρ))
/-- Planes that may be missing. -/
def MayHold (ρ : Ring) {Self : Type} {ty : UScalarTy} : Option (base.Planes Self (UScalar ty)) → Option Grid → Prop
  | some x, some g => Holds ρ x g
  | none, none => True
  | _, _ => False

/-! ## Claims -/
/-- **Unknowns, weights and readers.** -/
def Weighs : Prop := Each fun B ρ => ∀ t, Valid t → (∀ κ, supply.Kind.slots κ t ⦃ r => r.val = slotsOf t κ ⦄) ∧
  (∀ κ (last : Slice Element) y, InUse t ρ κ ∨ κ = .Wire .Level ∨ κ = .Aimed .Level → (κ = .Gate → AreElems ρ last.val y ∧ y.length = t.slots.val) →
    supply.Kind.unknowns B κ t last ⦃ r => AreUnknowns ρ r.val (unknowns t ρ κ y) ⦄) ∧
  (ρ ≠ .Huge → (∀ j : Usize, j.val < t.n.val → supply.weights B t j ⦃ r => AreElems ρ r.val (weightsOf t ρ j.val) ⦄) ∧
    supply.all_weights B t ⦃ r => AreElems ρ r.val (allWeights t ρ) ⦄ ∧
    ∀ (a : Slice Element) y k, AreElems ρ a.val y → y.length = t.slots.val * k → 1 ≤ k → k ≤ 256 →
      supply.reader B t a ⦃ r => IsMat ρ r (reader t ρ y) ∧ r.high.val = [] ⦄)
/-- **A frame** is that of specs/large-engine.md. -/
def Framed : Prop := Words64 → ∀ t ρ κ (start : Usize), let F : Frame := ⟨t, κ, start.val⟩
  F.Ok ρ → F.Informed ρ → supply.Frame.new t ρ κ start ⦃ r => IsFrame ρ r F ⦄
/-- **A fit** holds the maps of its frame, and completes a word. -/
def Fitted : Prop := Each fun B ρ => ∀ F : Frame, F.Ok ρ → F.Informed ρ →
  (∀ start : Usize, start.val = F.start → supply.Fit.new B F.t F.κ start ⦃ r => IsFit ρ r F ⦄) ∧
  ∀ fit x v g h (count : Usize), IsFit ρ fit F → MayHold ρ x g → MayHold ρ v h → F.Feeds ρ g h count.val →
    supply.Fit.complete B fit F.t x v count ⦃ a b => Holds ρ a (F.complete ρ g h count.val).1 ∧ Holds ρ b (F.complete ρ g h count.val).2 ⦄

/-- **The word meets x** on the extra columns, where the unknowns of a gate stand for the columns of its cover. -/
def Meeting : Prop := ∀ (F : Frame) ρ x values count, F.Informed ρ → ∀ y ∈ F.extra ρ, ∀ i,
  let (z, k) := (F.complete ρ (some x) values count, y.1 * coords ρ + y.2)
  ((if F.Cover y.1 then z.2.val y.2 i else z.1.val k i : ℤ) : ZMod (pub ρ)) = x.val (F.plane ρ k) i

end Refine.LargeEngine
