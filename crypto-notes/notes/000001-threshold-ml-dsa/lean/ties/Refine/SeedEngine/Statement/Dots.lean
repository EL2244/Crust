import Refine.SeedEngine.Statement.Sides
import Rust.SeedEngineCheck.Funs
/-! # Dots in the check

The end of the paragraph on dots in section 10 of specs/seed-engine.md: the products of a line with a dot join into whole products. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit

/-- The dot as the check reads it, for groups of g lanes. -/
def asRead (d : Dot) (g : ℕ) : Dot := if Swaps d g then swapped d else d
/-- The lane of the line in row r, column c and lane o of the dot as read. -/
def laneOf (d : Dot) (g r c o : ℕ) : ℕ := (if Swaps d g then c * d.cols.val + r else r * d.cols.val + c) * d.outer.val + o

section
variable {R : Type} [CommRing R] (z : R) (d : Dot) (g : ℕ) (w : List R)
/-- The left factors: number b outer + o sums lane o of the entries (r, b) times the weights of the groups r outer + o. -/
def joinedLeft (x : List R) : List R := (List.range (d.inner.val * d.outer.val)).map fun n =>
  ∑ r ∈ range d.rows.val, w.getD (r * d.outer.val + n % d.outer.val) 0 * sideLane x d.left d.outer.val r (n / d.outer.val) (n % d.outer.val)
/-- The right factors: column c takes the basis element z^c. -/
def joinedRight (y : List R) : List R := (List.range (d.inner.val * d.outer.val)).map fun n =>
  ∑ c ∈ range d.cols.val, z ^ c * sideLane y d.right d.outer.val c (n / d.outer.val) (n % d.outer.val)
/-- The weighted sum of the values p of all lanes of the line. -/
def overLanes (p : ℕ → R) : R := ∑ r ∈ range (asRead d g).rows.val, ∑ o ∈ range d.outer.val,
  w.getD (r * d.outer.val + o) 0 * ∑ c ∈ range (asRead d g).cols.val, z ^ c * p (laneOf d g r c o)
/-- The linear part of lane i of a line, on the points x of wires and the public vector u. -/
def linearAt (L : Line) (x : ℕ → List R) (u : List R) (i : ℕ) : R := L.form.linear.elim 0 (fun a => (x a.val).getD i 0) -
  L.wire.elim 0 (fun a => (x a.val).getD i 0) - L.public.elim 0 fun _ => u.getD i 0
end

/-- **The products join.** The inner product of the factors is the weighted sum of the lanes of the dot. -/
def Joins : Prop := ∀ (R : Type) [CommRing R] (z : R) (d : Dot) (g : ℕ) (w : List R) (x : ℕ → List R), let e := asRead d g
  dot (joinedLeft e w (x e.left.wire.val)) (joinedRight z e (x e.right.wire.val)) =
    overLanes z d g w fun i => (dotLanes d (x d.left.wire.val) (x d.right.wire.val)).getD i 0

/-- Public vector p of the store is u. -/
def ShowsBits (m : ℕ) (s : store.Store) (p : Public) (u : List K) : Prop :=
  ∃ l, s.publics.val[p.val]? = some (.Words l) ∧ Planes m 1 u.length l.val u
def ShowsShort (s : store.Store) (p : Public) (u : List Fs) : Prop :=
  ∃ l, s.publics.val[p.val]? = some (.Residues l) ∧ RedS l.val ∧ l.val.map resS = u
/-- The linear parts of a line are there, where has and shows say what the store holds. -/
structure Linear {S : Type} (has : Wire → List S → Prop) (shows : Public → List S → Prop) (L : Line) (x : ℕ → List S) (u : List S) :
    Prop where
  wires : ∀ a ∈ L.form.linear.toList ++ L.wire.toList, has a (x a.val) ∧ (x a.val).length = L.count.val
  shown : ∀ p ∈ L.public, shows p u ∧ u.length = L.count.val
/-- A line with the dot d keeps the rules of section 10, and its sides are there. room is a cap of the statement, not a rule. -/
structure Dotted {S : Type} (g : ℕ) (has : Wire → List S → Prop) (L : Line) (d : Dot) (x : ℕ → List S) : Prop where
  dot : L.dot = some d
  sizes : DotOk d ∧ d.cols.val ≤ g ∧ L.count.val = d.rows.val * d.cols.val * d.outer.val
  room : max d.rows.val d.cols.val * d.inner.val * d.outer.val < cap
  sides : ∀ a ∈ [d.left.wire, d.right.wire], has a (x a.val) ∧ d.outer.val ∣ (x a.val).length
  less : L.wire = none ∨ L.public = none

/-- dots::shorts appends the factors and gives the weighted linear parts. -/
def JoinsShorts : Prop := Words64 → ∀ s L d x u (w : Slice fp.P) (a b : alloc.vec.Vec fp.P), let e := asRead d 26
  Dotted 26 (HasShort s) L d x → Linear (HasShort s) (ShowsShort s) L x u → RedPs w.val → e.rows.val * d.outer.val ≤ w.val.length →
  a.val.length < 2 ^ 48 → b.val.length < 2 ^ 48 → check.dots.shorts s L w a b ⦃ r a' b' =>
    IsP26 r (overLanes genP d 26 (elsP w.val) fun i => inP (linearAt L x u i)) ∧
    (∃ v, a'.val = a.val ++ v ∧ RedPs v ∧ elsP v = joinedLeft e (elsP w.val) ((x e.left.wire.val).map inP)) ∧
    ∃ v, b'.val = b.val ++ v ∧ RedPs v ∧ elsP v = joinedRight genP e ((x e.right.wire.val).map inP) ⦄

/-- The same for dots::bits. -/
def JoinsBits : Prop := Words64 → ∀ (P : Plan) s L d x u (w : Slice k.K) (a b : alloc.vec.Vec k.K), let e := asRead d 256
  Valid P.terms → Dotted 256 (HasBits (deg P) s) L d x → Linear (HasBits (deg P) s) (ShowsBits (deg P) s) L x u →
  e.rows.val * d.outer.val ≤ w.val.length → a.val.length < 2 ^ 48 → b.val.length < 2 ^ 48 → check.dots.bits P s L w a b ⦃ r a' b' =>
    elK r = overLanes gen d 256 (elsK w.val) (linearAt L x u) ∧
    elsK a'.val = elsK a.val ++ joinedLeft e (elsK w.val) (x e.left.wire.val) ∧
    elsK b'.val = elsK b.val ++ joinedRight gen e (x e.right.wire.val) ⦄

end Refine.SeedEngine.Batch.Check
