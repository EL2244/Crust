import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Moulin.Counted.IntPad
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Cost.Game
open Classical Shared.Games Shared.GamesMoulin Cost.Val
open Cost.Data (code)
open scoped ENNReal

instance : Fact (23 ≤ 23) := ⟨le_rfl⟩

end Cost.Game
