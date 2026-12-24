import Moulin.Proof.Engine.KerTop
import Moulin.Proof.Engine.Sound
import MoulinUnaided.Proof.Shared.LaxHop
import MoulinUnaided.Proof.Shared.LaxRedrawTop
import MoulinUnaided.Proof.Shared.LaxRunIso
import MoulinUnaided.Proof.Shared.LaxRunSplit
import MoulinUnaided.Proof.Shared.LaxStop
import MoulinUnaided.Proof.Shared.LaxTop
import MoulinUnaided.Proof.Shared.Rows
open Moulin.Engine
namespace MoulinUnaided.Engine.Shared
theorem givesLax : GivesLax :=
  Lax.gives_of (Lax.stops soundness kernels rows Tail.tails) Lax.splits Lax.isolates (Lax.Hop.hops Lax.isolates)
    (Redraw.Lax.redraws Lax.isolates)
end MoulinUnaided.Engine.Shared
