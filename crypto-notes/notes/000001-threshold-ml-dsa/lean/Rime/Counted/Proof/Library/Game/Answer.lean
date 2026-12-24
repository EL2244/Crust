import Rime.Counted.Proof.Library.Game.Pads
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace Rime.Counted.Library.Game
open Classical Shared.Games Shared.GamesRime Cost.Val
open Cost.Data (code)
open scoped ENNReal

instance : Fact (514 + 6146 ≤ 2 ^ 13) := ⟨by decide⟩
instance : Fact (2 ^ 11 ≤ 2 ^ 12) := ⟨by decide⟩
end Rime.Counted.Library.Game
