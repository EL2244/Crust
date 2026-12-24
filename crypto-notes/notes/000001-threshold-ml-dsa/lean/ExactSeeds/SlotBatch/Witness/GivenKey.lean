import ExactSeeds.SlotBatch.Witness.KeyMet
import ExactSeeds.Prep.Proof.KeyWired
/-! # The written program of key generation among 25 holders, as a circuit on nine slots -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Key.Wide
open Classical Finset Common
open ExactSeeds.Witness (chain25)
open SlotBatch.Witness

/-- What the program reads: 6,308 cubes, 630 groups of coefficients, 126 groups of lines, and the code. -/
def writtenPlan : ExactSeeds.Prep.Key.Plan := ⟨6308, 630, 25, 126, Cols, fun l => chain25 l⟩
variable (κ : Eight) (expandA : Rho → Mat)
theorem plan_eq : (bare κ expandA).plan = writtenPlan :=
  congrArg (fun i => @ExactSeeds.Prep.Key.Plan.mk 6308 630 25 126 Cols i fun l => chain25 l) (Subsingleton.elim ..)
theorem terms_le (i : ZMod 25) : ExactSeeds.Prep.Wiring.terms (chain25 i) ≤ 17 := (le_rfl : 17 ≤ 17)
theorem written_facts : let D := (bare κ expandA).written
    (D.times.Ok ∧ D.times.tied + 4 ≤ D.times.depth ∧ ∀ x, 1 ≤ D.round x ∧ D.round x ≤ D.times.depth) ∧ D.Computes ∧
      (Fintype.card D.Node ≤ 312550 ∧ ∑ x, (D.prods x).length ≤ 312550) :=
  let ⟨a, b, c, _⟩ := ExactSeeds.Prep.Key.Wired.written (bare κ expandA) 17 most terms_le
  ⟨a, b, c.1.trans_eq (size_bare κ expandA), c.2.trans_eq (size_bare κ expandA)⟩
theorem gates_le : writtenPlan.run.2.length ≤ 312550 := by
  obtain ⟨κ⟩ : Nonempty Eight := ⟨∅, ⟨Iio 8, by decide⟩, empty_subset _⟩
  obtain ⟨-, -, -, -, e, -⟩ := ExactSeeds.Prep.Key.Wired.written (bare κ 0) 17 most terms_le
  rw [size_bare, plan_eq] at e
  exact e
/-- The written program with its claims. -/
def keyCircuit : Circuit κ expandA where
  Node := (bare κ expandA).written.Node
  nodes := (bare κ expandA).written.nodes
  round := (bare κ expandA).written.round
  prods := (bare κ expandA).written.prods
  lin := (bare κ expandA).written.lin
  opens := (bare κ expandA).written.opens
  times := ⟨(written_facts κ expandA).1.1, (written_facts κ expandA).1.2.1⟩
  rounds := (written_facts κ expandA).1.2.2
  computes := (written_facts κ expandA).2.1
  small := (written_facts κ expandA).2.2
end ExactSeeds.SlotBatch.Prep.Key.Wide
