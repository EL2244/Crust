import MoulinHelped.Counted.Proof.Programs.GameRel
/-! # A test of key consistency with no search for a key

Where few parties have stored shares of a key, key consistency asks whether t has a valid preimage, which no reduction
can decide. The test here takes the key from the shares that the honest runs of its key generation hold, and checks
stored shares, rows and given cells against it. -/
open Common MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def TagsHold (y : Vals) : Prop := byCoef (369, 81) (fun b => shareBlock y b * tagKey y - tagAt y b) = 0
def Newest (s : State G) (A : Mat) (key : KeyInfo) (x : Pair) : Prop := let r := (G.params key.committee).row
  InRange x ∧ Passes r x ∧ Common.image A x = key.t ∧ ∃ c, cut (2944, 1280) (c 0) = keyAndGram r x ∧ TagsHold (c 0) ∧
    ∀ j ∈ G.members key.committee \ G.corrupt, shareAt s.stored (j, key) = some (curve (G.f key.committee) c (G.point j))
/-- The test, over all keys. -/
def broken' (_ : Unit) (s : State G) : X Bool := do
  let l ← s.reports.mapM fun x => (x.2, ·) <$> call (Ora.a x.2.rho)
  pure (decide (∃ of, ¬ ∃ y, ∀ x ∈ l, x.1.keyNo = of → Newest s x.2 x.1 y))
end MoulinHelped.Counted.Programs
