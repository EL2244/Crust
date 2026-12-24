import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Counted.Proof.Library.IntPad
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.Library.Game
open Classical Shared.Games Shared.GamesRime Cost.Val
open Cost.Data (code)
open scoped ENNReal

instance : Fact (23 ≤ 23) := ⟨le_rfl⟩

end Rime.Counted.Library.Game
