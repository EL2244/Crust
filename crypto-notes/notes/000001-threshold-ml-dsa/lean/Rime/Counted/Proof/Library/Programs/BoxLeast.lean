import Common.Hops.Proof.Eval
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.Potential.Kept
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Library.Programs.Box
open Classical Finset Shared.Games Shared.GamesRime Cost.Val Common
open Cost.Data (code)
open scoped ENNReal

instance : Fact (14 ≤ 23) := ⟨by decide⟩
end Rime.Counted.Library.Programs.Box
