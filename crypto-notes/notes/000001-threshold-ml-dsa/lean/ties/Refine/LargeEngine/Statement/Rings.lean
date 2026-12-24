import Refine.SeedEngine.Statement.Galois
import Rust.LargeEngine.Types
/-! # Rings, points, vectors and texts

Section 1 of specs/large-engine.md, with the parts of section 7 and the traces and the widest ring of section 8, and with no code in sight but the names of rings and terms. Values are integers, which a ring reads
modulo the size of its words. -/
noncomputable section
namespace Refine.LargeEngine
open Finset Polynomial Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open seed_engine (Abort)
open Common (Bytes)
open Rust (le number)
open Refine.Mldsa (read)

/-! ## Rings -/
/-- The modulus of the words that hold values. -/
def size : Ring → ℕ | .Bit => 2 | .Small => 2 ^ 32 | .Wide => 2 ^ 64 | .Q => q | .Huge => 2 ^ 128
/-- The modulus of public scalars, elements and matrices. It is a multiple of the size. -/
def pub : Ring → ℕ | .Bit => 2 ^ 1 | .Small => 2 ^ 64 | .Wide => 2 ^ 64 | .Q => q | .Huge => 2 ^ 128
/-- The bits n of a value, the coordinates w of a point, the lanes of a slot, the degree of the check ring and the number of a ring. -/
def bitsOf : Ring → ℕ | .Bit => 1 | .Small => 17 | .Wide => 64 | .Q => 23 | .Huge => 104
def coords : Ring → ℕ | .Q => 1 | _ => 8
def lanes : Ring → ℕ | .Q => 1 | _ => 4
def degreeOf : Ring → ℕ | .Q => 11 | _ => 256
def numberOf : Ring → ℕ | .Bit => 0 | .Small => 1 | .Wide => 2 | .Q => 3 | .Huge => 4
/-- The modulus of the points at z. For residues it is z, so that a point is one residue. -/
def modulus (ρ : Ring) {R : Type} [CommRing R] (z : R) : R := match ρ with | .Q => z | _ => modulusE 8 z
/-- The ring of points, and its element z. -/
abbrev Pt (ρ : Ring) := AdjoinRoot (modulus ρ X : (ZMod (pub ρ))[X])
def zed (ρ : Ring) : Pt ρ := AdjoinRoot.root _
/-- The point with these coordinates. -/
def elem (ρ : Ring) (f : ℕ → ℤ) : Pt ρ := ∑ c ∈ range (coords ρ), (f c : Pt ρ) * zed ρ ^ c
/-- The coordinates of a point, each under the modulus, with zeros from w on. -/
def coord (ρ : Ring) (y : Pt ρ) : ℕ → ℤ :=
  epsilon fun f => (∀ c, 0 ≤ f c ∧ f c < pub ρ) ∧ (∀ c, coords ρ ≤ c → f c = 0) ∧ elem ρ f = y
/-- Tr(z^i y). -/
def traceAt (ρ : Ring) (i : ℕ) (y : Pt ρ) : ℤ := ∑ c ∈ range (coords ρ), coord ρ (zed ρ ^ (i + c) * y) c
/-- The low bits of the value x, which a text holds. For residues this is the residue. -/
def low (ρ : Ring) (bits : ℕ) (x : ℤ) : ℕ := (x % size ρ).toNat % 2 ^ bits

/-! ## Holders, slots and weights -/
/-- The number in the whole list of the holder with rank j, and the degree f'. -/
def numberAt (t : Terms) (j : ℕ) : ℕ := (t.numbers.val[j % 256]!).val
def deg (t : Terms) : ℕ := t.f.val + t.slots.val - 1
def slotAt (ρ : Ring) (s : ℕ) : Pt ρ := match ρ with | .Q => -(s : Pt .Q) | ρ => digits (zed ρ) s
def pointAt (t : Terms) (ρ : Ring) (j : ℕ) : Pt ρ :=
  match ρ with | .Q => (numberAt t j + 1 : ℕ) | ρ => digits (zed ρ) (t.base.val + numberAt t j)
/-- The terms of a whole list. -/
def Whole (t : Terms) : Prop := t.base = t.slots ∧ ∀ j < 256, numberAt t j = j
/-- The test on the terms alone. On a part a party also tests them against its keys (Derives). -/
structure Valid (t : Terms) : Prop where
  rising : ∀ i, i + 1 < t.n.val → numberAt t i < numberAt t (i + 1)
  corrupt : 1 ≤ t.f.val
  slots : 1 ≤ t.slots.val ∧ t.slots.val ≤ t.base.val ∧ 2 ≤ t.base.val
  majority : 2 * deg t < t.n.val
  apart : t.base.val + numberAt t (t.n.val - 1) < 256 ∧ t.n.val + t.base.val ≤ 256
/-- Three bytes, and for a part the slots of the list and the numbers. -/
def termBytes (t : Terms) : Bytes := le 1 t.n.val ++ le 1 t.f.val ++ le 1 t.slots.val ++
  if Whole t then [] else le 1 t.base.val ++ (List.range (min t.n.val 256)).flatMap fun j => le 1 (numberAt t j)
/-- The numbers of two ranks. -/
def ends (t : Terms) (a b : ℕ) : Bytes := le 1 (numberAt t a) ++ le 1 (numberAt t b)
/-- The weight of node i at x, in interpolation from these nodes. -/
def weightAt {R : Type} [CommRing R] (nodes : List R) (x : R) (i : ℕ) : R :=
  ∏ k ∈ (range nodes.length).erase i, (x - nodes.getD k 0) * Ring.inverse (nodes.getD i 0 - nodes.getD k 0)
/-- All weights, by target and then by node. -/
def weightTable {R : Type} [CommRing R] (nodes targets : List R) : List R :=
  targets.flatMap fun x => (List.range nodes.length).map (weightAt nodes x)

/-! ## Vectors and matrices -/
/-- Planes of values: val c i is lane i of plane c. A reading of the code fixes only planes and lanes under the counts. -/
structure Grid where
  planes : ℕ
  count : ℕ
  val : ℕ → ℕ → ℤ
/-- A public matrix. -/
structure Mat where
  rows : ℕ
  cols : ℕ
  val : ℕ → ℕ → ℤ

namespace Grid
def zero (planes count : ℕ) : Grid := ⟨planes, count, fun _ _ => 0⟩
/-- x + a y. -/
def addScaled (x y : Grid) (a : ℤ) : Grid := { x with val := fun c i => x.val c i + a * y.val c i }
/-- x with the lanes of y added from lane a on. -/
def addAt (x : Grid) (a : ℕ) (y : Grid) : Grid :=
  { x with val := fun c i => x.val c i + if a ≤ i ∧ i < a + y.count then y.val c (i - a) else 0 }
/-- Some planes, and some lanes. -/
def rows (x : Grid) (a len : ℕ) : Grid := ⟨len, x.count, fun c => x.val (a + c)⟩
def part (x : Grid) (a len : ℕ) : Grid := ⟨x.planes, len, fun c i => x.val c (a + i)⟩
/-- x with plane c replaced. -/
def setPlane (x : Grid) (c : ℕ) (y : ℕ → ℤ) : Grid := { x with val := Function.update x.val c y }
/-- The point in lane i of the planes from k w on. -/
def point (ρ : Ring) (x : Grid) (k i : ℕ) : Pt ρ := elem ρ fun c => x.val (k * coords ρ + c) i
/-- The planes of count points. -/
def ofPoints (ρ : Ring) (count : ℕ) (y : ℕ → Pt ρ) : Grid := ⟨coords ρ, count, fun c i => coord ρ (y i) c⟩
/-- The values of plane c that a text holds. -/
def shown (ρ : Ring) (bits : ℕ) (x : Grid) (c : ℕ) : List ℕ := (List.range x.count).map fun i => low ρ bits (x.val c i)
/-- Each plane in whole bytes. -/
def bytes (ρ : Ring) (bits : ℕ) (x : Grid) : Bytes := (List.range x.planes).flatMap fun c => pack bits (x.shown ρ bits c)
/-- From lists of values, one for each plane. -/
def ofLists (count : ℕ) (l : List (List ℕ)) : Grid := ⟨l.length, count, fun c i => ((l.getD c []).getD i 0 : ℕ)⟩
end Grid

/-- The values of one plane in whole bytes. A reader refuses another length, a fill bit 1 and a residue from q on. -/
def planeOf (ρ : Ring) (bits count : ℕ) (b : Bytes) : Option (List ℕ) := match ρ with | .Q => unpackQ count b | _ => unpack bits count b
def gridOf (ρ : Ring) (bits planes count : ℕ) (b : Bytes) : Option Grid :=
  let each := (count * bits + 7) / 8
  if b.length = planes * each then
    Grid.ofLists count <$> (List.range planes).mapM fun c => planeOf ρ bits count ((b.drop (c * each)).take each) else none

namespace Mat
def zero (rows cols : ℕ) : Mat := ⟨rows, cols, fun _ _ => 0⟩
def keep (m : Mat) (rows : ℕ) : Mat := { m with rows := rows }
/-- The product with planes, one for each column, and its sum with the planes y. -/
def times (m : Mat) (x : Grid) : Grid := ⟨m.rows, x.count, fun r i => ∑ c ∈ range m.cols, m.val r c * x.val c i⟩
def apply (m : Mat) (x y : Grid) : Grid := y.addScaled (m.times x) 1
/-- The matrix modulo N. -/
def modulo (m : Mat) (N : ℕ) : Matrix (Fin m.rows) (Fin m.rows) (ZMod N) := fun r c => m.val r c
/-- The inverse modulo N of a square matrix, or zero if it has none. -/
def inverse (m : Mat) (N : ℕ) : Mat :=
  ⟨m.rows, m.rows, fun r c => if h : r < m.rows ∧ c < m.rows then (((m.modulo N)⁻¹ ⟨r, h.1⟩ ⟨c, h.2⟩).val : ℕ) else 0⟩
end Mat
/-- The matrix over the values of a matrix of points with these columns. -/
def expand (ρ : Ring) (y : List (Pt ρ)) (cols : ℕ) : Mat :=
  let w := coords ρ
  ⟨y.length / cols * w, cols * w, fun r c => coord ρ (y.getD (r / w * cols + c / w) 0 * zed ρ ^ (c % w)) (r % w)⟩
/-- The map from the points at the nodes to those at the targets. -/
def interp (ρ : Ring) (nodes targets : List (Pt ρ)) : Mat := expand ρ (weightTable nodes targets) nodes.length

/-- The points of a vector in its ring, or none. -/
abbrev Vector := Option (Ring × Grid)
/-- The planes of a vector. -/
def Vector.grid (v : Vector) : Grid := (v.map (·.2)).getD (.zero 0 0)
/-- Each plane in whole bytes, with the bits of the ring. -/
def Vector.bytes : Vector → Bytes
  | some (ρ, x) => x.bytes ρ (bitsOf ρ)
  | none => []

/-! ## Texts -/
/-- A string of bits, lowest first. -/
abbrev Bits := List Bool
def toBits (w n : ℕ) : Bits := (List.range w).map n.testBit
def ofBits (l : Bits) : ℕ := Nat.ofDigits 2 (l.map Bool.toNat)
/-- Zeros fill the last byte. -/
def textBytes (l : Bits) : Bytes := le ((l.length + 7) / 8) (ofBits l)
def textOf (b : Bytes) : Bits := toBits (8 * b.length) (number b)
/-- All planes in order, with no fill between them. -/
def Grid.text (ρ : Ring) (bits : ℕ) (x : Grid) : Bits :=
  (List.range x.planes).flatMap fun c => (x.shown ρ bits c).flatMap (toBits bits)
def Vector.text : Vector → Bits
  | some (ρ, x) => x.text ρ (bitsOf ρ)
  | none => []
/-- The next count values and the rest of the text. Malformed if it is too short, or for a residue from q on. -/
def takeValues (ρ : Ring) (bits count : ℕ) (l : Bits) : Except Abort (List ℕ × Bits) :=
  let v := (List.range count).map fun i => ofBits ((l.drop (i * bits)).take bits)
  if count * bits ≤ l.length ∧ (ρ = .Q → ∀ x ∈ v, x < q) then .ok (v, l.drop (count * bits)) else .error .Malformed
/-- The next planes. -/
def takeGrid (ρ : Ring) (bits planes count : ℕ) (l : Bits) : Except Abort (Grid × Bits) :=
  (fun (x : List (List ℕ) × Bits) => (Grid.ofLists count x.1, x.2)) <$>
    (List.range planes).foldlM (init := ([], l)) fun x _ => (fun y => (x.1 ++ [y.1], y.2)) <$> takeValues ρ bits count x.2
/-- All has been read but for under eight bits, which are zero. -/
def Spent (l : Bits) : Prop := l.length < 8 ∧ ∀ b ∈ l, b = false

/-! ## Streams -/
/-- A stream and the bytes that it has given. -/
abbrev Source := Tape × ℕ
/-- One plane of count values. A draw of residues has no value if the stream holds too few strings under q. -/
def drawPlane (ρ : Ring) (bits count : ℕ) (s : Source) : Option (List ℕ × Source) := match ρ with
  | .Q => (manyBelowQ s.1 count s.2).map fun x => (x.1, s.1, x.2)
  | .Bit => some (split 1 count (number (read s.1 s.2 ((count + 7) / 8))), s.1, s.2 + (count + 7) / 8)
  | _ => let each := (bits + 7) / 8
    some ((List.range count).map fun i => number (read s.1 (s.2 + each * i) each) % 2 ^ bits, s.1, s.2 + each * count)
/-- A value, a refusal, or nothing if a stream runs dry. -/
abbrev Try := ExceptT Abort Option
def must {α : Type} (e : Abort) (x : Option α) : Try α := some (orElse e x)
def drawn {α : Type} (x : Option α) : Try α := x.map .ok
def need (c : Prop) (e : Abort) : Try Unit := some (if c then .ok () else .error e)
def sure {α : Type} (x : Except Abort α) : Try α := some x

/-- **The rings of points.** No clause here says that they cover those of specs/large-engine.md, which reads points modulo 2^17 and 2^104 where the
code computes public points modulo 2^64 and 2^128 and the points of wires modulo 2^32 and 2^128. Coordinates exist
and are unique. For valid terms all slots and points have unit differences. -/
def Pointed : Prop := ∀ ρ : Ring, size ρ ∣ pub ρ ∧ (∀ y, elem ρ (coord ρ y) = y) ∧
  (∀ f c, c < coords ρ → coord ρ (elem ρ f) c = f c % pub ρ) ∧ (∀ y c, coords ρ ≤ c → coord ρ y c = 0) ∧
  ∀ t, Valid t → ((List.range t.slots.val).map (slotAt ρ) ++ (List.range t.n.val).map (pointAt t ρ)).Pairwise fun x y => IsUnit (x - y)

end Refine.LargeEngine
