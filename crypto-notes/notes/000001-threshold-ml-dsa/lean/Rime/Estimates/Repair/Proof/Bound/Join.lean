import Rime.Estimates.Proof.Bound.Names
import Rime.Estimates.Proof.Box.Code
import Rime.Estimates.Proof.Box.Top
import Rime.Estimates.Proof.Figures.Top
import Rime.Estimates.Proof.Sessions.All
import Rime.Estimates.Repair.Proof.Bound.Bound
import Rime.Estimates.Repair.Proof.Bound.Row
import Rime.Estimates.Repair.Proof.Bound.RowSide
import Rime.Estimates.Repair.Proof.MsisTwo
import Rime.Estimates.Repair.Proof.Recorded.Zero
import Rime.Estimates.Repair.Proof.ShownShape
import Rime.Estimates.Repair.Proof.ShownTop
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
theorem layers : Layers := ⟨tools, Sess.two tools, Shown.shows, Shown.passed, Rest.Share.sessions tools, Rest.Share.shape,
  Rest.Core.boundFlags tools, Figs.holdsFlags, Recorded.masked⟩
theorem shapes : Shapes := ⟨Shown.shape, Rest.Core.profiles,
  fun ρ W C' j h => let ⟨a, b, c⟩ := Rest.Core.passing ρ W C'; ⟨_, a, b, c, (Rest.Core.coded j h).1 ρ W⟩,
  fun t j h => (Rest.Core.coded j h).2 t⟩
theorem through {p : Route} (hp : p.Holds) (key : Keygen.Claims) (last : Moves.LastShape) : Through p :=
  ⟨bound layers hp, counted_of layers hp, quantum_of layers hp, host,
    rows_of tools Common.Hop.lasts hp shapes key.2.2.2.1 last key.2.2.2.2.1 key.2.2.2.2.2, names,
    sides_of tools hp key.2.2.2.1 last key.2.2.2.2.1 key.2.2.2.2.2⟩
end Rime.Estimates.Repair.Bound
