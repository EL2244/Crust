import Refine.SeedEngine.Proof.Check.Fits
import Rust.Std.Spec
/-! # The laws of the traits Whole and Big, over which the generic code of check.rs is proved once -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] (C : Checks R) (good : T → Prop) (el : T → R)

/-- The word a is the element y, and the words l are the elements y. -/
def Is (a : T) (y : R) : Prop := good a ∧ el a = y
def Are (l : List T) (y : List R) : Prop := (∀ a ∈ l, good a) ∧ l.map el = y
/-- The inner product of block m of x and block n of y, for blocks of size entries, with zeros where a list ends. -/
def cross (x y : List R) (size m n : ℕ) : R := ∑ k ∈ Finset.range size, x.getD (m * size + k) 0 * y.getD (n * size + k) 0
/-- What add_pairs adds at m b + n. -/
def pairOf (x y : List R) (size m n : ℕ) : R :=
  if m = n then cross x y size m m else if m < n then cross x y size m m + cross x y size m n + cross x y size n m + cross x y size n n else 0
/-- new is old plus these pairs. -/
def Paired (old new : List T) (x y : List R) (b size : ℕ) : Prop := new.length = old.length ∧ (∀ a ∈ new, good a) ∧
  ∀ m < b, ∀ n < b, (new.map el).getD (m * b + n) 0 = (old.map el).getD (m * b + n) 0 + pairOf x y size m n

structure WholeLaws (W : check.Whole T) : Prop where
  clone : ∀ a, W.coremarkerCopyInst.cloneInst.clone a = ok a
  clone' : ∀ a, W.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone a = ok a
  zero : ∃ z, W.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default = ok z ∧ Is good el z 0
  plus : ∀ a b, good a → good b → W.plus a b ⦃ r => Is good el r (el a + el b) ⦄
  minus : ∀ a b, good a → good b → W.minus a b ⦃ r => Is good el r (el a - el b) ⦄
  times : ∀ a b, good a → good b → W.times a b ⦃ r => Is good el r (el a * el b) ⦄
  draw : ∀ st t i (n : Usize) (out : alloc.vec.Vec T) l j, n.val < 2 ^ 40 → out.val.length < 2 ^ 40 → Gives st t i →
    C.draw t n.val i = some (l, j) → W.draw_many st n out ⦃ st' r => (∃ v, r.val = out.val ++ v ∧ Are good el v l) ∧ Gives st' t j ⦄
  draws : ∀ t a b i l j, C.draw t (a + b) i = some (l, j) →
    l.length = a + b ∧ ∃ k, C.draw t a i = some (l.take a, k) ∧ C.draw t b k = some (l.drop a, j)
  none : ∀ t i, C.draw t 0 i = some ([], i)
  nodes : Nodes C.nodes ∧ C.nodes 1 = 1
  node : ∀ m : Usize, m.val < 15 → W.node m ⦃ r => Is good el r (C.nodes m.val) ⦄
  is_node : ∀ a, good a → W.is_node a ⦃ r => (r = true ↔ Meets C.nodes (el a)) ⦄
  basis : ∀ (n : Usize) a, n.val ≤ 15 → good a →
    W.basis n a ⦃ r => Are good el r.val ((List.range n.val).map fun j => lag C.nodes n.val j (el a)) ⦄
  dot : ∀ a b : Slice T, (∀ x ∈ a.val, good x) → (∀ x ∈ b.val, good x) → a.val.length = b.val.length →
    W.dot a b ⦃ r => Is good el r (dot (a.val.map el) (b.val.map el)) ⦄
  of : ∀ m planes count d v, IsVec m planes C.whole count d v → v.There →
    W.of d ⦃ r => Are good el r.val (C.values v) ∧ r.val.length = count ⦄
  wrap : ∀ m planes (v : alloc.vec.Vec T), (∀ a ∈ v.val, good a) → ∀ (_ : ∀ n, C.whole ≠ .L n := by exact fun _ h => by cases h),
    W.wrap v ⦃ d => IsVec m planes C.whole v.val.length d (C.wrap (v.val.map el)) ⦄
  mix : ∀ (v w : Slice T) (size count : Usize), (∀ a ∈ v.val, good a) → (∀ a ∈ w.val, good a) → 1 ≤ w.val.length → w.val.length ≤ 8 →
    count.val ≤ size.val → (w.val.length - 1) * size.val + count.val ≤ v.val.length →
    W.mix v w size count ⦃ r => Are good el r.val (mixed (v.val.map el) (w.val.map el) size.val count.val) ⦄

/-- A small line whose vectors are there. -/
structure Small (P : Plan) (x : Mem) (L : Line) : Prop where
  ring : L.ring = C.small
  count : L.count.val < cap
  form : FormOk P L.form C.small L.count.val ∧ ∀ w ∈ formWires L.form, (x.points w).There
  wire : ∀ a ∈ L.wire, IsWire P a.val C.small L.count.val ∧ (x.points a.val).There
  shown : ∀ u ∈ L.public, IsShown P u.val C.small L.count.val ∧ (x.publics u.val).There
  star : ∀ w ∈ starWires L.form, (x.points w).There
/-- The products of row i. -/
def productsAt (x : ℕ → Vec) (L : Line) (i : ℕ) : R :=
  (L.form.products.val.map fun p => entry C L (x p.1.val) i * entry C L (x p.2.val) i).sum
/-- The groups are named well, there are some, and their wires are there. -/
structure Ready (P : Plan) (x : Mem) (g : check.Groups T) : Prop where
  grouped : Grouped C P good g
  some : g.entries.val ≠ []
  there : ∀ e ∈ g.entries.val, (x.points e.left.val).There ∧ (x.points e.right.val).There
  grouping : C.small ≠ .Large

/-- The rings of a check on lists of lanes. -/
structure Rings : Prop where
  ne : C.small ≠ C.whole
  narrow : ∀ n, C.small ≠ .Z n ∧ C.whole ≠ .Z n
  whole : C.whole ≠ .P
  six : C.whole = .Six → C.small = .P
  pack : (C.small = .Bit → C.pack = 256) ∧ (C.small = .Short → C.pack = 26)
  large : C.whole ≠ .Large ∧ (C.whole = .Large6 → C.small = .Large)
/-- A small vector has no lane past its count, and all lanes if it is there. -/
def Lanes : Prop := ∀ m planes count d v, IsVec m planes C.small count d v →
  (C.lanes v).length ≤ count ∧ (v.There → (C.lanes v).length = count)
/-- new is old and then the words for y. -/
def Grows (old new : List T) (y : List R) : Prop := ∃ v, new = old ++ v ∧ Are good el v y

/-- The laws that the levels need. -/
structure LevelLaws (B : check.Big T) : Prop where
  whole : WholeLaws C good el B.WholeInst
  pack : (∃ n : Usize, B.PACK = ok n ∧ n.val = C.pack) ∧ 0 < C.pack ∧ C.pack ≤ 256 ∧ C.small ≠ C.whole
  pairs : B.pairs = check.add_pairs B.WholeInst
  cross : ∀ P s x, Check.All.Base P → Stands P s x → ∀ g, Ready C good P x g → B.cross P s g ⦃ r => r.val.length = 64 ∧ (∀ a ∈ r.val, good a) ∧
    ∀ m < 8, ∀ n < 8, (r.val.map el).getD (m * 8 + n) 0 =
      cross (leftLanes C el g x.points) (rightLanes C g x.points) (C.pack * g.size.val) m n ⦄
  fold : ∀ P s x, Check.All.Base P → Stands P s x → ∀ g, Ready C good P x g → ∀ (first next : Slice T) (u v : alloc.vec.Vec T),
    first.val.length = 8 → (∀ a ∈ first.val, good a) → (∀ a ∈ next.val, good a) →
    (next.val.map el = [1] ∨ (C.whole = .K ∧ next.val.length = 8)) → u.val = [] → v.val = [] →
    B.fold P s g first next u v ⦃ u' v' =>
      let twice (l : List R) := blend (next.val.map el) (C.pack * upto g.size.val next.val.length)
        (blend (first.val.map el) (C.pack * g.size.val) l)
      Are good el u'.val (twice (leftLanes C el g x.points)) ∧ Are good el v'.val (twice (rightLanes C g x.points)) ⦄
  second : ∀ P s x, Check.All.Base P → Stands P s x → ∀ g, Ready C good P x g → C.whole = .K → ∀ first sums : Slice T,
    first.val.length = 8 → (∀ a ∈ first.val, good a) → sums.val.length = 64 → (∀ a ∈ sums.val, good a) →
    B.second P s g first sums ⦃ r => Paired good el sums.val r.val (blend (first.val.map el) (C.pack * g.size.val) (leftLanes C el g x.points))
      (blend (first.val.map el) (C.pack * g.size.val) (rightLanes C g x.points)) 8 (C.pack * upto g.size.val 8) ⦄
/-- The laws that batch needs too. -/
structure BigLaws (B : check.Big T) : Prop extends LevelLaws C good el B where
  grouping : C.small ≠ .Large
  rings : Rings C
  lanes : Lanes C
  star : ∀ P s x, Check.All.Base P → Stands P s x → ∀ L (w : Slice T) (u v : alloc.vec.Vec T), Small C P x L → (∀ a ∈ w.val, good a) →
    upto L.count.val C.pack ≤ w.val.length → u.val.length < 2 ^ 60 → v.val.length < 2 ^ 60 → B.star s L w u v ⦃ u' v' =>
      Grows good el u.val u'.val (starLefts C x.points (L, w.val.map el)) ∧ Grows good el v.val v'.val (starRights C x.points (L, w.val.map el)) ⦄
  rows : ∀ P s x, Check.All.Base P → Stands P s x → ∀ L (w : Slice T) (products : Bool), Small C P x L → (∀ a ∈ w.val, good a) →
    upto L.count.val C.pack ≤ w.val.length → B.rows P s L w products ⦃ r => Is good el r (∑ i ∈ Finset.range L.count.val,
      rowWeight C (L, w.val.map el) i * (plain C x L i + if products then productsAt C x.points L i else 0)) ⦄
  starless : ∀ s L w u v, L.form.star = none → B.star s L w u v = ok (u, v)
  joined : ∀ P s x, All.Base P → Stands P s x → ∀ L d (w : Slice T) (u v : alloc.vec.Vec T), Small C P x L → L.dot = some d →
    All.DotFits C P L d → (x.points d.left.wire.val).There → (x.points d.right.wire.val).There → (∀ a ∈ w.val, good a) →
    (asRead d C.pack).rows.val * d.outer.val ≤ w.val.length → u.val.length < 2 ^ 48 → v.val.length < 2 ^ 48 → B.joined P s L w u v ⦃ r u' v' =>
      Is good el r (overLanes C.basis d C.pack (w.val.map el) (plain C x L)) ∧
      Grows good el u.val u'.val (dotLefts C x.points (L, w.val.map el)) ∧ Grows good el v.val v'.val (dotRights C x.points (L, w.val.map el)) ⦄

end Refine.SeedEngine.Batch.Check.Proof
