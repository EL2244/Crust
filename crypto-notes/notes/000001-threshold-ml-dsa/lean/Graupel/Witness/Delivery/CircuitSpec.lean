import Graupel.Statement.Delivery.Claim
import Graupel.Witness.CorrectSpec
/-! # Graupel: what the bounds on delivery ask beyond the circuit

The first form asks that the evaluator's test read the rows and the streams alone. Running the circuit does not give this,
and does not rule it out. For an evaluator that passes all blocks, the PRF's advantage is the one term that is left. -/
noncomputable section
namespace Graupel.Luck
open Common Graupel.Live

/-- For an evaluator that passes all blocks, both terms on the table are 0. -/
def NoTableTerms : Prop := ∀ E : Evaluator, (∀ b, E.passes b) → ∀ t a,
  advTable (attemptTrial (ownTest E) t a) = 0 ∧ advTable (batchTrial (ownTest E) t) = 0
/-- The first form at two signers, for some evaluator that meets its premises and is no program: the PRF's advantage is the one term of the
bound that no number bounds. -/
def PrfAlone : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ E.Alike ∧ ReadsRows E ∧ ∀ (F : Primitives E) msg,
  0.965 * (1 / 1800 - 2 ^ (-990 : ℝ) - 2 ^ (-34 : ℝ)) - advPrf (ignoring F) 2 2 ∅ ⟨{0, 1}, 0⟩ {0} msg 0 -
    (2 ^ (-990 : ℝ) + 2 ^ (-193 : ℝ)) ≤ delivery F 2 2 ∅ ⟨{0, 1}, 0⟩ {0} msg
/-- Control: an evaluator can run the circuit, be right, and have a test that reads more than the rows and the streams. -/
def RunsNotRows : Prop := ∃ E : Evaluator, E.RunsCircuit ∧ E.Alike ∧ E.Correct (2 ^ (-130.91 : ℝ)) ∧ ¬ ReadsRows E
/-- Some evaluator, which is no program, runs the circuit, reads the rows and the streams alone, passes a block on each
table and is right. No claim says how many blocks it passes. -/
def RunsOnRows : Prop := ∃ E : Evaluator, E.RunsCircuit ∧ E.Alike ∧ ReadsRows E ∧ E.Passes ∧ E.Correct (2 ^ (-130.91 : ℝ))
end Graupel.Luck
