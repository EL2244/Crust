import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Model.FewerAttempts
import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Proof.Oracle.Lifted.Base
import Rime.Witness.Live.KeyEval
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
theorem via_self {Z α : Type} {V : Z → Type} (p : Prog Z V α) : p.via (fun z => call z) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
end Rime.BoundSessions.Model.Wit
