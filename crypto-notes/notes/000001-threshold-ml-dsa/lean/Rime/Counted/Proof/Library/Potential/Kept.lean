import Quantum.Proof.BuiltOwn
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1100
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
namespace Cost.Chain
open Classical Function Shared.Games Shared.GamesRime Common Cost.Val
open Cost.Data (code)
open scoped ENNReal

instance : Fact (23 ≤ 23) := ⟨le_rfl⟩
end Cost.Chain
