import Refine.SeedEngine.Statement.Checks
/-! # The claims of the check are those of the model

These facts read no code. They let the lemmas on rows, levels and Open in SeedEngine speak of the steps of Statement.Check. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open seed_engine.program hiding Ring Unit

/-- **A layout loses no entry.** In b blocks a claim has the error of its parts, and the parts after a level have the error of the
next claim of the model. -/
def Layouts : Prop := ∀ (R : Type) [CommRing R] (C : Checks R) (p : Parts R) (b : ℕ), 0 < C.pack → 0 < b → C.pack ∣ p.xs.length →
  (p.laid C b).error (b * p.size C b) = p.error C ∧ ∀ apart kept z, C.pack ∣ (p.next C b apart kept z).xs.length ∧
    (p.next C b apart kept z).error C =
      ((p.laid C b).next C.nodes b (p.size C b) () (fun m => kept.getD (m - 1) 0) z).error (p.size C b)

section Ring
variable {R : Type} [CommRing R] (C : Checks R) (P : Plan) (f : Folds)
/-- Row i of a line: its form less the wire and the reply. -/
def row (x : Mem) (L : Line) (i : ℕ) : R :=
  (L.form.products.val.map fun p => entry C L (x.points p.1.val) i * entry C L (x.points p.2.val) i).sum + plain C x L i +
    L.form.star.elim 0 fun a => (starOf L.count.val (C.lanes (x.points a.1.val)) (C.lanes (x.points a.2.val))).getD i 0
/-- Lane i of a dot. -/
def dotAt (x : Mem) (d : Dot) (i : ℕ) : R := (dotLanes d (C.lanes (x.points d.left.wire.val)) (C.lanes (x.points d.right.wire.val))).getD i 0
/-- The error of the first claim of slot s is the weighted sum of the rows and parts in this slot. -/
def WeighsIn (x : Mem) : Prop := ∀ w s, (claimIn C P f x w s x.points).error C = ((smalls C P f w ++ wholes C P f w).map fun l =>
  partsIn C P x s l + match l.1.slot, l.1.dot with
  | some a, none => if a.val = s then ∑ i ∈ Finset.range l.1.count.val, rowWeight C l i * row C x l.1 i else 0
  | some a, some d => if a.val = s then overLanes C.basis d C.pack l.2 fun i => dotAt C x d i + plain C x l.1 i else 0
  | none, _ => rowWeight C l 0 * row C x l.1 s).sum
/-- After the last level X and Y have one entry, on all coins and all memories in which the second wires of its stars have their lengths. -/
def EndsIn : Prop := f.blocks.val ≠ [] → ∀ (x : ℕ → Mem) (t : ℕ → Tape) (i j : ℕ → ℕ) (σ : ℕ → Side R),
  (∀ u ∈ nats f.small.val, ∀ a ∈ (line P u).form.star, (C.lanes ((x 0).points a.2.val)).length = (node P a.2.val).count.val) →
  Side.batch C P f (x 0) (t 0) (i 0) = some (σ 0, j 0) →
  (∀ l < f.blocks.val.length, (σ l).fold C P f (x (l + 1)) l (t (l + 1)) (i (l + 1)) = some (some (σ (l + 1)), j (l + 1))) →
  ∀ now, ((σ f.blocks.val.length).main now).size C 1 = 1
/-- The same two notions where all products are whole. -/
def WeighsWhole (x : Mem) : Prop := ∀ w, (wholeClaim C P f x w).error C =
  ((smalls C P f w).map fun l => ∑ i ∈ Finset.range l.1.count.val, rowWeight C l i * row C x l.1 i).sum
def EndsWhole : Prop := f.blocks.val ≠ [] → ∀ (x : ℕ → Mem) (t : ℕ → Tape) (i j : ℕ → ℕ) (σ : ℕ → Side R),
  (∀ u ∈ nats f.small.val, ∀ a ∈ (line P u).form.star, (C.lanes ((x 0).points a.2.val)).length = (node P a.2.val).count.val) →
  Side.batchWhole C P f (x 0) (t 0) (i 0) = some (σ 0, j 0) →
  (∀ l < f.blocks.val.length, (σ l).fold C P f (x (l + 1)) l (t (l + 1)) (i (l + 1)) = some (some (σ (l + 1)), j (l + 1))) →
  ∀ now, ((σ f.blocks.val.length).main now).size C 1 = 1
end Ring

section Wide
variable {n : ℕ} (P : Plan) (f : Folds)
/-- The same three notions in the ring over 2^n. -/
def rowL (x : Wide.Seen (Lam n)) (L : Line) (i : ℕ) : Lam n :=
  (L.form.products.val.map fun p => (x.points p.1.val).getD i 0 * (x.points p.2.val).getD i 0).sum + Wide.plain x L i +
    L.form.star.elim 0 fun a => (starOf L.count.val (x.points a.1.val) (x.points a.2.val)).getD i 0
def WeighsL (x : Wide.Seen (Lam n)) : Prop := ∀ w s, (Wide.claimIn P f x w s x.points).error (Wide.checkL n) =
  (((Wide.lines P f w).filter (inSlot s)).map fun l => ∑ i ∈ Finset.range l.1.count.val, Wide.rowWeight l i * rowL x l.1 i).sum
def EndsL (n : ℕ) : Prop := f.blocks.val ≠ [] → ∀ (x : ℕ → Wide.Seen (Lam n)) t i (kept : ℕ → List (Lam n)) (z : ℕ → Lam n)
  (σ : ℕ → Wide.Side (Lam n)), (∀ u ∈ nats f.small.val, ∀ a ∈ (line P u).form.star, ((x 0).points a.2.val).length = (node P a.2.val).count.val) →
  σ 0 = .batch P f (x 0) t i → (∀ l < f.blocks.val.length, σ (l + 1) = (σ l).fold (x (l + 1)) (blocks f l) (kept l) (z l)) →
  ∀ now, ((σ f.blocks.val.length).main now).size (Wide.checkL n) 1 = 1
end Wide

/-- **The first claim weighs all rows.** -/
def Weighs : Prop := ∀ P, Plain P → CheckOk P → ∀ f ∈ allFolds P, ∀ s x, Stands P s x → RowsThere P f x →
  match f.ring with
  | .K => WeighsIn checkK P f x
  | .L n => WeighsL P f (seenOf P x n.val)
  | .Six => WeighsIn checkSix P f x
  | .P26 => WeighsIn checkP P f x
  | .Large6 => WeighsWhole checkLarge P f x
  | _ => WeighsIn checkF P f x
/-- **The levels end on one entry.** -/
def Ends : Prop := ∀ P, CheckOk P → ∀ f ∈ allFolds P, match f.ring with
  | .K => EndsIn checkK P f
  | .L n => EndsL P f n.val
  | .Six => EndsIn checkSix P f
  | .P26 => EndsIn checkP P f
  | .Large6 => EndsWhole checkLarge P f
  | _ => EndsIn checkF P f

end Refine.SeedEngine.Batch.Check
