import ExactSeeds.Prep.Statement.KeyProgram
import ExactSeeds.Prep.Statement.Sized
/-! # Key generation: a straight-line program of small size

The claim shows that a small program exists, as in `Statement.Sized`. A node is a kept bit. Nodes and products are counted gate by
gate. **The wiring and its public coefficients are not written here, and the work for them has no bound.** `Statement.KeyWritten`
writes a program of this size out. Adders are plain ripples,
and an adder that several rows of the code share is counted once for each group of lines. The number of terms of a sum, entered
bits, squares and the places of link and check are not counted. Among nine holders the size is 253,260 nodes, where the script of
the design counts 215,635 with lines at their mean. -/
noncomputable section
namespace ExactSeeds.Prep.Key
open Classical Finset KeyBatch Lines
open Common hiding shown
open Sizes (carries)
open scoped BigOperators

/-- The rounds. The folds open in rounds 67 and 68, the seed in round 69 and `t` in round 70. -/
def schedule : Times where
  enter F := if F = .wide then 4 else 1
  diff := 3
  high := 67
  seed := 69
  tied := 4
  depth := 70

namespace Design
variable (D : Design)
/-- The adders of the code for each group of lines, 20 carries for the fold of each line modulo `q`, and 14 and 15 carries for the
further summand and the fold of each line modulo `p`. -/
def size : ℕ := ∑ F, (D.count F + D.M - 1) / D.M * carries D.chain (width F) + 20 * D.g + 29 * (D.g * 5)
/-- Some straight-line program computes the folds on this schedule, with at most `m` nodes and `m` products. -/
def Built (T : Times) (m : ℕ) : Prop := ∃ (Node : Type) (_ : Fintype Node) (round : Node → ℕ), ∃ prods lin opens,
  T.Ok ∧ T.tied + 4 ≤ T.depth ∧ (∀ x, 1 ≤ round x ∧ round x ≤ T.depth) ∧
  Computes { D with
    times := T, Node := Node, nodes := inferInstance, round := round, prods := prods, lin := lin, opens := opens } ∧
  Fintype.card Node ≤ m ∧ ∑ x, (prods x).length ≤ m

/-- **A program of the stated size computes the folds** in 70 rounds, for each setting, count, bound and code whose lines of ten bits
are within the bound on `Q`. -/
def Sized : Prop := ∀ D : Design, (∀ i, ((D.chain i).most 10 + 15) / 2 ^ 10 ≤ 19) → D.Built schedule D.size
end Design
end ExactSeeds.Prep.Key
