import Refine.SeedEngine.Statement.Check
import Refine.SeedEngine.Proof.Primes.TermClaims
/-! # The check over P

The paragraph on places modulo P in section 1 of specs/serac.md. The generic steps of check.rs call these functions. The
claims read residues from the words of the store. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives)
open Check (upto blend)

/-- n elements from place i of a stream on, and the place after them. -/
def drawSix (t : Tape) (n i : ℕ) : Option (List Six × ℕ) :=
  (manyBelowWide t (6 * n) i).map fun a => ((List.range n).map fun c => sixFrom (a.1.drop (6 * c)), a.2)
/-- r is the list old with words for the elements y after it. -/
def Grown (old r : List prime.Six) (y : List Six) : Prop := ∃ v, r = old ++ v ∧ RedSix v ∧ elsSix v = y

/-- **Whole elements.** A draw returns if the stream holds enough strings under the greatest multiple of P. -/
def WholeSix : Prop := Words64 → let W := prime.Six.Insts.Seed_engineCheckWhole
  (∀ a b, RedP a.val → RedP b.val → W.plus a b ⦃ r => IsSix r (elSix a + elSix b) ⦄ ∧ W.minus a b ⦃ r => IsSix r (elSix a - elSix b) ⦄ ∧
    W.times a b ⦃ r => IsSix r (elSix a * elSix b) ⦄ ∧ W.is_node a ⦃ r => (r = true ↔ Meets nodeSix (elSix a)) ⦄ ∧
    ∀ n : Usize, n.val ≤ 15 → W.basis n a ⦃ r => Grown [] r.val ((List.range n.val).map fun j => lag nodeSix n.val j (elSix a)) ⦄) ∧
  (∀ m : Usize, m.val < 15 → W.node m ⦃ r => IsSix r (nodeSix m.val) ⦄) ∧
  (∀ st t i (n : Usize) (out : alloc.vec.Vec prime.Six) l j, n.val < 2 ^ 40 → out.val.length < 2 ^ 40 → Gives st t i →
    drawSix t n.val i = some (l, j) → W.draw_many st n out ⦃ st' r => Grown out.val r.val l ∧ Gives st' t j ⦄) ∧
  (∀ v, W.wrap v ⦃ d => d = .Six v ⦄ ∧ W.of (.Six v) ⦃ r => r.val = v.val ⦄) ∧
  ∀ v w : Slice prime.Six, RedSix v.val → RedSix w.val →
    (v.val.length = w.val.length → W.dot v w ⦃ r => IsSix r (dot (elsSix v.val) (elsSix w.val)) ⦄) ∧
    ∀ size count : Usize, 1 ≤ w.val.length → count.val ≤ size.val → (w.val.length - 1) * size.val + count.val ≤ v.val.length →
      W.mix v w size count ⦃ r => Grown [] r.val (mixed (elsSix v.val) (elsSix w.val) size.val count.val) ⦄

/-- The weight of row i: that of its group times a power of X. -/
def weightP (w : List Six) (i : ℕ) : Six := w.getD (i / 6) 0 * genS ^ (i % 6)
/-- Row i of a line, with no star: the linear part less the wire and the reply, and the products if they count. -/
def rowP (s : store.Store) (L : Line) (products : Bool) (i : ℕ) : Six :=
  let x := wordAt Six s.points.val
  L.form.linear.elim 0 (fun a => x a.val i) - L.wire.elim 0 (fun a => x a.val i) - L.public.elim 0 (fun u => wordAt Six s.publics.val u.val i) +
    if products then (L.form.products.val.map fun p => x p.1.val i * x p.2.val i).sum else 0
/-- The left factor for lane k of s in a star with count rows: the weights times the lanes of x that this lane meets. -/
def turnedP (w : List Six) (count : ℕ) (x : ℕ → Six) (k : ℕ) : Six := ∑ i ∈ range count,
  weightP w i * ((if k % 256 + i < 256 then 1 else -1) * x (k - k % 256 + (k % 256 + i) % 256))
/-- The lanes of the groups that the entries name, with and without their weights. -/
def leftP (s : store.Store) (g : check.Groups prime.Six) : List Six := g.entries.val.flatMap fun e => (List.range 6).map fun a =>
  (elsSix g.weights.val).getD e.weight.val 0 * genS ^ a * wordAt Six s.points.val e.left.val (6 * e.group.val + a)
def rightP (s : store.Store) (g : check.Groups prime.Six) : List Six := g.entries.val.flatMap fun e => (List.range 6).map fun a =>
  wordAt Six s.points.val e.right.val (6 * e.group.val + a)
/-- Vector w holds residues and has this group. -/
def GroupP (s : store.Store) (w group : ℕ) : Prop := ∃ count < cap, HasP s.points.val w count ∧ 6 * group < count
/-- Each entry names two groups and a weight, and a block takes an eighth of the entries. -/
structure GroupsP (s : store.Store) (g : check.Groups prime.Six) : Prop where
  weights : RedSix g.weights.val
  size : g.size.val = upto g.entries.val.length 8 ∧ g.entries.val.length < cap
  entries : ∀ e ∈ g.entries.val, GroupP s e.left.val e.group.val ∧ GroupP s e.right.val e.group.val ∧ e.weight.val < g.weights.val.length

/-- **Rows, stars and groups.** The entries of a star have the weighted sum of its rows as their inner product. -/
def BigSix : Prop := Words64 → let B := prime.Six.Insts.Seed_engineCheckBig
  B.PACK = .ok 6#usize ∧ ∀ (P : Plan) (s : store.Store),
  (∀ (L : Line) (w : Slice prime.Six), L.count.val < cap → RedSix w.val → upto L.count.val 6 ≤ w.val.length →
    (∀ products, (∀ a ∈ formWires L.form, HasP s.points.val a L.count.val) → (∀ a ∈ L.wire, HasP s.points.val a.val L.count.val) →
      (∀ u ∈ L.public, HasP s.publics.val u.val L.count.val) → B.rows P s L w products ⦃ r =>
        IsSix r (∑ i ∈ range L.count.val, weightP (elsSix w.val) i * rowP s L products i) ⦄) ∧
    ∀ x y : alloc.vec.Vec prime.Six, x.val.length < 2 ^ 60 → y.val.length < 2 ^ 60 →
      (L.form.star = none → B.star s L w x y = .ok (x, y)) ∧ ∀ a ∈ L.form.star, ∀ p ≤ 32, L.count.val ≤ 256 →
        HasP s.points.val a.1.val (256 * p) → HasP s.points.val a.2.val (256 * p) →
        let u := (List.range (256 * p)).map (turnedP (elsSix w.val) L.count.val (wordAt Six s.points.val a.1.val))
        let v := (List.range (256 * p)).map (wordAt Six s.points.val a.2.val)
        B.star s L w x y ⦃ x' y' => Grown x.val x'.val u ∧ Grown y.val y'.val v ⦄ ∧ dot u v = ∑ i ∈ range L.count.val,
          weightP (elsSix w.val) i * starAt p (wordAt Six s.points.val a.1.val) (wordAt Six s.points.val a.2.val) 0 i) ∧
  ∀ g, GroupsP s g →
    B.cross P s g ⦃ r => Grown [] r.val ((List.range 64).map fun c => ∑ k ∈ range (6 * g.size.val),
      (leftP s g).getD (c / 8 * (6 * g.size.val) + k) 0 * (rightP s g).getD (c % 8 * (6 * g.size.val) + k) 0) ⦄ ∧
    (∀ first sums, B.second P s g first sums = .ok sums) ∧
    ∀ (first next : Slice prime.Six) (x y : alloc.vec.Vec prime.Six), first.val.length = 8 → RedSix first.val →
      x.val.length < 2 ^ 60 → y.val.length < 2 ^ 60 → B.fold P s g first next x y ⦃ x' y' =>
        Grown x.val x'.val (blend (elsSix first.val) (6 * g.size.val) (leftP s g)) ∧
        Grown y.val y'.val (blend (elsSix first.val) (6 * g.size.val) (rightP s g)) ⦄

end Refine.SeedEngine.Batch.Words
