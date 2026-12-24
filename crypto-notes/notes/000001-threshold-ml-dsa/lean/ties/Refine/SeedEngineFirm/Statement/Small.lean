import Refine.SeedEngineFirm.Statement.Fields
/-! # Claims in the clear: small and whole values

The forms of claims in section 5 of specs/exact-robust.md and section 4 of specs/frazil-robust.md. A small value is read as its image
in the check ring. Over 2^n all values count modulo 2^22. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open seed_engine.program.firm (Test Last Summed Tallied)

/-- A check ring of the search. A small value has parts coordinates under top, each in width bytes. z is the element whose powers number
the coordinates of a point, join gives the element with some coefficients, and pick the weight for this ring. -/
structure Dead (R T : Type) extends Field R T where
  (parts top width : ℕ)
  ofCoords : List ℕ → R
  z : R
  point : ℕ → R
  slot : keys.Terms → ℕ → R
  join : List ℕ → R
  pick : Batch.Weights → R

def deadK (m : ℕ) : Dead K k.K := ⟨fieldK, 1, 2 ^ m, 1, fun l => inE m l[0]!, zeta m, pointE m, slotE, fun _ => 0, (·.k)⟩
def deadF : Dead F fq.F := ⟨fieldF, 1, q, 3, fun l => l[0]!, 2, fun j => inF (pointQ j), fun _ s => -s, fOf, (inF ·.q)⟩
def deadP : Dead P26 fp.P := ⟨fieldP, 1, 1021, 2, fun l => l[0]!, 2, fun j => inP (pointS j), fun _ s => -s, pOf, (inP ·.s)⟩
def deadL (m : ℕ) : Dead (Lam 22) lam.Lam := ⟨fieldL m 22, m, 2 ^ 22, 3, fun l => along (zetaL m 22) m (l[·]!), zetaL m 22, pointZ m 22,
  fun t => slotZ t 22, fun l => along (genL 22) l.length (l[·]!), (·.l 22)⟩

/-- The rings of whole values. -/
def IsWhole : Ring → Prop
  | .K | .F | .L _ | .Six | .P26 | .Large6 => True
  | _ => False
/-- The bits of a value modulo 2^n, and else one. -/
def bitsOf : Ring → ℕ
  | .Z n => n.val
  | _ => 1

namespace Dead
variable {R T : Type} [CommRing R] (C : Dead R T)
/-- The class of the ring, and whether it lies over 2^22. -/
def cls : ℕ := classOf C.whole
def Wide : Prop := C.cls = 3
/-- l holds the coordinates of y. -/
def Coords (l : List ℕ) (y : R) : Prop := l.length = C.parts ∧ (∀ c ∈ l, c < C.top) ∧ C.ofCoords l = y
def coords (y : R) : List ℕ := if ∃ l, C.Coords l y then epsilon (C.Coords · y) else .replicate C.parts 0
/-- Coordinate b of a point of bits or modulo 2^n, or a residue. -/
def coordinate (y : R) (b n : ℕ) : ℕ :=
  if C.cls = 0 then (C.coords y)[0]! / 2 ^ b % 2 else if C.Wide then (C.coords y)[b]! % 2 ^ n else (C.coords y)[0]!
/-- Two small values agree, over 2^22 in the low n bits of each coordinate. -/
def Agree (n : ℕ) (a b : R) : Prop := ∀ c ∈ C.coords (a - b), (if C.Wide then c % 2 ^ n else c) = 0
/-- The bytes of a value, whole or small, their count, and the value that some bytes hold. -/
def put (whole : Prop) (y : R) : Bytes := if whole then encode 2 C.whole (C.wrap [y]) else (C.coords y).flatMap (le C.width)
def size (whole : Prop) : ℕ := if whole then ringBytes C.whole 1 else C.parts * C.width
def take (whole : Prop) (b : Bytes) : Option R :=
  if whole then (decode C.whole 1 b).map fun v => (C.values v).getD 0 0 else
    let l := (List.range C.parts).map fun c => number ((b.drop (C.width * c)).take C.width)
    if b.length = C.size False ∧ ∀ c ∈ l, c < C.top then some (C.ofCoords l) else none
/-- One value for each entry of forms, which fill the bytes. -/
def takeAll : List Prop → Bytes → Option (List R)
  | [], b => if b = [] then some [] else none
  | w :: l, b => (C.take w (b.take (C.size w))).bind fun y => (takeAll l (b.drop (C.size w))).map (y :: ·)
/-- Lane i of a vector of a ring. -/
def lane (ring : Ring) (v : Vec) (i : ℕ) : R := (if IsWhole ring then C.values v else C.lanes v).getD i 0
/-- The weight of holder j over a panel at the point a. -/
def at' (U j : ℕ) (a : R) : R := SeedEngine.weight C.point a U j
/-- The value at a of the polynomial of degree f through the first f + 1 of the points y of the holders U, by rank. -/
def through (f U : ℕ) (y : List R) (a : R) : R :=
  let first := (listed U).take (f + 1)
  (first.mapIdx fun i j => C.at' (first.map (2 ^ ·)).sum j a * y.getD i 0).sum
/-- The points lie on this polynomial. -/
def Fit (f U : ℕ) (y : List R) : Prop := ∀ a ∈ ((listed U).zipIdx.drop (f + 1)), C.through f U y (C.point a.1) = y.getD a.2 0

/-! ## Readings -/
/-- Eight words hold the small value y. -/
def IsPt (a : Array U64 8#usize) (y : R) : Prop := ∃ l, C.Coords l y ∧ nats a.val = l ++ List.replicate (8 - C.parts) 0
/-- One lane of points that holds y. -/
def IsLane (m : ℕ) (ring : Ring) (d : store.Data) (y : R) : Prop :=
  if IsWhole ring then C.Holds d [y] else if C.Wide then ∃ l, d = .Wide l ∧ nats l.val = C.coords y
  else if ring = .Bit then ∃ l, d = .Words l ∧ nats l.val = (List.range m).map fun c => C.coordinate y c 1
  else ∃ l, d = .Residues l ∧ nats l.val = C.coords y
end Dead

end Refine.SeedEngineFirm
