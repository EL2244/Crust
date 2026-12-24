import Moulin.Proof.Engine.KerTop
import Moulin.Proof.Engine.Sound
import MoulinUnaided.Proof.Shared.HopTop
import MoulinUnaided.Proof.Shared.RedrawTop
import MoulinUnaided.Proof.Shared.Rows
import MoulinUnaided.Proof.Shared.RunIso
import MoulinUnaided.Proof.Shared.RunSplit
import MoulinUnaided.Proof.Shared.RunStop
import MoulinUnaided.Proof.Shared.Top
open Moulin.Engine
namespace MoulinUnaided.Engine.Shared
theorem realizes : Realizes :=
  gives_of (stops soundness kernels rows Tail.tails) splits isolates (Hop.hops isolates) (Redraw.redraws isolates)
end MoulinUnaided.Engine.Shared
