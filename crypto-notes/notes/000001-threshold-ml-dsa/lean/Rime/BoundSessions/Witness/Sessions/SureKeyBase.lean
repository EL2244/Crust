import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.BoundSessions.Model.Sessions
import Rime.BoundSessions.Statement.Loose
import Rime.Proof.Oracle.Lifted.Base
import Rime.Witness.Live.KeyEval
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model.Honest
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n}
namespace Rite
variable (i j : Party (setting ρ W))
theorem lead_led {C : PieceSet (setting ρ W)} {i} (h : C ∈ dealtBy i) : dealer C = some i := by simpa using (List.mem_filter.1 h).2
end Rite
end Rime.BoundSessions.Model.Honest
