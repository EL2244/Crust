import Common.Hops.Proof.Eval
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Rime.BoundSessions.Statement.Loose
import Rime.Proof.Box.Many
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Statement
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n}

abbrev frame (ρ : Row) (W : World ρ.n) (tries : ℕ) := Core.Many.frame ρ W tries

end Rime.BoundSessions.Statement
