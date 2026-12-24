import Refine.SeedEngine.Statement.Levels
/-! # What the proofs on check.rs use of a plan -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.All
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
variable {R : Type} [CommRing R] (C : Checks R) (P : Plan) (f : Folds)

structure Base : Prop where
  terms : Valid P.terms
  nodes : ∀ w < P.nodes.val.length, (node P w).count.val < cap
structure DotFits (L : Line) (d : Dot) : Prop where
  ring : L.ring = .Bit ∨ L.ring = .Short
  sizes : DotOk d ∧ d.cols.val ≤ C.pack ∧ L.count.val = d.rows.val * d.cols.val * d.outer.val
  room : max d.rows.val d.cols.val * d.inner.val * d.outer.val < cap
  alone : L.form.products.val = [] ∧ L.form.star = none ∧ L.parts.val = [] ∧ (L.wire = none ∨ L.public = none)
  sides : ∀ a ∈ [d.left.wire, d.right.wire], ∃ c, IsWire P a.val L.ring c ∧ d.outer.val ∣ c
/-- A line beside n slots. -/
def LineFits (n : ℕ) (L : Line) : Prop := (∀ d ∈ L.dot, L.ring = C.small ∧ DotFits C P L d) ∧
  (∀ a ∈ L.parts.val, L.ring = C.small ∧ IsWire P a.val L.ring L.count.val ∧ (node P a.val).slot.val < n) ∧ match L.slot with
  | some s => s.val < n ∧ (L.ring = C.whole ∨ L.form.star ≠ none → s.val = 0) ∧ FormOk P L.form L.ring L.count.val ∧
      (∀ a ∈ L.wire, IsWire P a.val L.ring L.count.val) ∧ ∀ u ∈ L.public, IsShown P u.val L.ring L.count.val
  | none => L.ring = C.whole ∧ L.count.val = 1 ∧ L.form.products.val = [] ∧ L.form.star = none ∧ L.wire = none ∧ L.public = none ∧
      ∃ a ∈ L.form.linear, ∃ c, IsWire P a.val L.ring c ∧ n ≤ c
structure Blocks : Prop where
  bounds : ∀ b ∈ nats f.blocks.val, 2 ≤ b ∧ b ≤ 8
  first : f.blocks.val ≠ [] → 0 < groups C P f → blocks f 0 = 8
  split : f.split = true → C.whole = .K ∧ 0 < groups C P f ∧ (f.blocks.val ≠ [] → 2 ≤ f.blocks.val.length ∧ blocks f 1 = 8)
structure Places : Prop where
  lengths : f.small.val.length < cap ∧ f.whole.val.length < cap ∧ f.further.val.length < cap
  last : match f.last with
    | none => f.blocks.val = []
    | some a => f.blocks.val ≠ [] ∧ IsWire P a.1.val C.whole 1 ∧ a.2.val < P.steps.val.length ∧
      ∃ u ∈ (step P a.2.val).public, IsShown P u.val C.whole 1
/-- The slots that lines may name. The claim of one slot adds all its lines to one sum. -/
def room : Bool → ℕ
  | true => 2 ^ 64
  | false => 1 + f.further.val.length
structure FitsAs (alone : Bool) : Prop where
  small : ∀ i ∈ nats f.small.val, i < P.lines.val.length ∧ (line P i).ring = C.small
  whole : ∀ i ∈ nats f.whole.val, i < P.lines.val.length ∧ (line P i).ring = C.whole
  lines : ∀ i ∈ order f, LineFits C P (room f alone) (line P i)
  size : ((order f).map fun i => (line P i).count.val * ((line P i).form.products.val.length + 1) + starLanes P i + joined P i).sum < cap
  places : Places C P f
  one : f.blocks.val ≠ [] → alone = false → f.further.val = []
  bare : alone = true → ∀ i ∈ order f, (line P i).parts.val = [] ∧ (line P i).slot ≠ none
abbrev Fits : Prop := FitsAs C P f false

end Refine.SeedEngine.Batch.Check.All
