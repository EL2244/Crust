import Ml87.Glaze.Moulin.Statement.Field
import Ml87.Common.Dist
import Ml87.Glaze.Moulin.Statement.Sampler
import Ml87.Glaze.Common.Hardness
import Ml87.Common.MLDSA
import Common.Hops.Game
import Common.Threshold
import Common.Channels.Statement.Board
import Ml87.Glaze.Common.Hops.Proof.Eval
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Common.Tools.Ring
import Ml87.Glaze.Common.Tools.Prog
import Ml87.Glaze.Common.Tools.Law
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Common.Tools.Renyi
-- A copy of `MoulinUnaided.Proof.First.Hosts`, cut to what is used here, with no constant changed.
/-! # A fixed table commutes with binding -/
noncomputable section
namespace MoulinUnaided.Middle
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
theorem fixed_bind' {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (k : α → Prog Z V β) :
    fixed g (p.bind k) = (fixed g p).bind fun a => fixed g (k a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (k a)).symm
  | draw q f ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x f ih => exact ih _
variable (bad : ℕ → Prop) (i : ℕ)
variable {bad i}
end MoulinUnaided.Middle
