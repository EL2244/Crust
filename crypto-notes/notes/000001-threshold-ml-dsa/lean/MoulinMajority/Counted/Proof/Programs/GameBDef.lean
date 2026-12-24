import MoulinMajority.Counted.Proof.Programs.GameRel
/-! # A test of key consistency on stored shares

`Newest` says that a key lies in range, passes the test of its row, has the image t, and fits the stored share of each
honest member of its committee. The test `broken'` is set when, for some key number, no key meets `Newest` for all
reports with that number. -/
open Common
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def Newest (s : State G) (A : Mat) (key : KeyInfo) (x : Pair) : Prop := let r := (G.params key.committee).row
  InRange x ∧ Passes r x ∧ Common.image A x = key.t ∧ ∃ c, c 0 = keyAndGram r x ∧
    ∀ j ∈ G.members key.committee \ G.corrupt, shareAt s.stored (j, key) = some (curve (G.f key.committee) c (G.point j))
/-- The test, over all keys. -/
def broken' (_ : Unit) (s : State G) : X Bool := do
  let l ← s.reports.mapM fun x => (x.2, ·) <$> call (Ora.a x.2.rho)
  pure (decide (∃ of, ¬ ∃ y, ∀ x ∈ l, x.1.keyNo = of → Newest s x.2 x.1 y))
end MoulinMajority.Counted.Programs
