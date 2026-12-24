import Quantum.Proof.BuiltOwn
import Moulin.Counted.ToAllStep
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 700
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
namespace Cost.All
open Classical Shared.Games Shared.GamesMoulin Cost.Val Common
open Cost.Data (code)
open scoped ENNReal

instance : Fact (3 ≤ 24) := ⟨by decide⟩
end Cost.All
