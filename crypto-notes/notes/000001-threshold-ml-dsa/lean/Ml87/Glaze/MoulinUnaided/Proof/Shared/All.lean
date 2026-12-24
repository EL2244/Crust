import Ml87.Glaze.Moulin.Proof.Engine.KerTop
import Ml87.Glaze.Moulin.Proof.Engine.Sound
import Ml87.Glaze.MoulinUnaided.Proof.Shared.HopTop
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawTop
import Ml87.Glaze.MoulinUnaided.Proof.Shared.Rows
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RunIso
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RunSplit
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RunStop
import Ml87.Glaze.MoulinUnaided.Proof.Shared.Top
-- A copy of `MoulinUnaided.Proof.Shared.All`, cut to what is used here, with no constant changed.
open Moulin.Engine
namespace MoulinUnaided.Engine.Shared
theorem realizes : Realizes :=
  gives_of (stops soundness kernels rows Tail.tails) splits isolates (Hop.hops isolates) (Redraw.redraws isolates)
end MoulinUnaided.Engine.Shared
