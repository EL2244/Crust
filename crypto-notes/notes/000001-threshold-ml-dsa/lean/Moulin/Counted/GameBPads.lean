import Moulin.Counted.GameANonce
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
namespace Cost.Game
open Classical Shared.Games Shared.GamesMoulin Cost.Val
open Cost.Data (code)
open scoped ENNReal

instance : Fact (128 ≤ 128) := ⟨le_rfl⟩
instance : Fact (23 ≤ 23) := ⟨le_rfl⟩
end Cost.Game
