import Refine.SeedEngine.Statement.Dots
import Refine.SeedEngine.Statement.Check
/-! # The small part of the check modulo p

Section 10 of specs/seed-engine.md: the check runs in the ring of p^26 elements as in F, with groups of 26 lanes. These are the calls
of check/short.rs that do more than pass their arguments on. PACK, node, joined, plus and minus are not claimed here. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Finset
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives)

/-- The words l are the elements y. -/
def ArePs (l : List fp.P) (y : List P26) : Prop := RedPs l ∧ elsP l = y
/-- Row i of a line on the points x and the public vector u, with or without its products. -/
def rowP (L : Line) (x : ℕ → List Fs) (u : List Fs) (products : Bool) (i : ℕ) : Fs := linearAt L x u i +
  if products then (L.form.products.val.map fun p => (x p.1.val).getD i 0 * (x p.2.val).getD i 0).sum else 0
/-- The lanes of the groups that the entries name, with and without their weights. -/
def leftsP (g : check.Groups fp.P) (x : ℕ → List Fs) : List P26 := g.entries.val.flatMap fun e => (List.range 26).map fun a =>
  (elsP g.weights.val).getD e.weight.val 0 * genP ^ a * inP ((x e.left.val).getD (26 * e.group.val + a) 0)
def rightsP (g : check.Groups fp.P) (x : ℕ → List Fs) : List P26 := g.entries.val.flatMap fun e => (List.range 26).map fun a =>
  inP ((x e.right.val).getD (26 * e.group.val + a) 0)
/-- There are entries, each names a weight and two groups that the store holds, and a block takes an eighth of them. -/
structure GroupsP (s : store.Store) (g : check.Groups fp.P) (x : ℕ → List Fs) : Prop where
  weights : RedPs g.weights.val
  size : g.size.val = upto g.entries.val.length 8 ∧ g.entries.val.length < cap ∧ g.entries.val ≠ []
  entries : ∀ e ∈ g.entries.val, e.weight.val < g.weights.val.length ∧
    ∀ a ∈ [e.left, e.right], HasShort s a (x a.val) ∧ 26 * e.group.val < (x a.val).length

/-- Draws by BelowP, and the fold of whole values. -/
def WholeP : Prop := Words64 →
  (∀ st t i (n : Usize) (out : alloc.vec.Vec fp.P) l j, n.val < 2 ^ 40 → out.val.length < 2 ^ 40 → Gives st t i →
    manyBelowP t (26 * n.val) i = some (l, j) → fp.P.Insts.Seed_engineCheckWhole.draw_many st n out ⦃ st' r =>
      (∃ v, r.val = out.val ++ v ∧ ArePs v (pList n.val l)) ∧ Gives st' t j ⦄) ∧
  ∀ (v w : Slice fp.P) (size count : Usize), RedPs v.val → RedPs w.val → 1 ≤ w.val.length → w.val.length ≤ 8 → count.val ≤ size.val →
    (w.val.length - 1) * size.val + count.val ≤ v.val.length → fp.P.Insts.Seed_engineCheckWhole.mix v w size count ⦃ r =>
      ArePs r.val (mixed (elsP v.val) (elsP w.val) size.val count.val) ⦄

/-- The weighted rows of a line, the products of the blocks of the first level, and the fold of this level. -/
def BigP : Prop := Words64 → ∀ (P : Plan) s x,
  (∀ (L : Line) u (w : Slice fp.P) products, L.count.val < cap → Linear (HasShort s) (ShowsShort s) L x u →
    (∀ p ∈ L.form.products.val, ∀ a ∈ [p.1, p.2], HasShort s a (x a.val) ∧ (x a.val).length = L.count.val) → RedPs w.val →
    upto L.count.val 26 ≤ w.val.length → fp.P.Insts.Seed_engineCheckBig.rows P s L w products ⦃ r =>
      IsP26 r (∑ i ∈ range L.count.val, (elsP w.val).getD (i / 26) 0 * genP ^ (i % 26) * inP (rowP L x u products i)) ⦄) ∧
  ∀ g, GroupsP s g x → let size := 26 * g.size.val
    fp.P.Insts.Seed_engineCheckBig.cross P s g ⦃ r => ArePs r.val ((List.range 64).map fun j =>
      ∑ k ∈ range size, (leftsP g x).getD (j / 8 * size + k) 0 * (rightsP g x).getD (j % 8 * size + k) 0) ⦄ ∧
    ∀ (first next : Slice fp.P) (a b : alloc.vec.Vec fp.P), first.val.length = 8 → RedPs first.val → a.val = [] → b.val = [] →
      fp.P.Insts.Seed_engineCheckBig.fold P s g first next a b ⦃ a' b' =>
        ArePs a'.val (blend (elsP first.val) size (leftsP g x)) ∧ ArePs b'.val (blend (elsP first.val) size (rightsP g x)) ⦄

end Refine.SeedEngine.Batch.Check
