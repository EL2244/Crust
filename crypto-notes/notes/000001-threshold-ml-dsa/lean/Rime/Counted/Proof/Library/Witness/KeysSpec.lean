import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Statement.Machine
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option exponentiation.threshold 1100
namespace Cost.Met
open Classical Finset Function Shared.Games Shared.GamesRime Common Cost.Val
open Cost.Data (code)

abbrev Inj (α : Type) [Data α] : Prop := Injective (code : α → Val)
end Cost.Met
