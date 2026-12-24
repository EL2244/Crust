import MoulinUnaided.Carries.Proof.Engine.Sound
import MoulinUnaided.Carries.Proof.Shared.HopTop
import MoulinUnaided.Carries.Proof.Shared.RedrawTop
import MoulinUnaided.Carries.Proof.Shared.RunIso
import MoulinUnaided.Carries.Proof.Shared.RunSplit
import MoulinUnaided.Carries.Proof.Shared.RunStop
import MoulinUnaided.Carries.Proof.Shared.Top
import MoulinUnaided.Proof.Shared.All
open Moulin.Engine
namespace MoulinUnaided.Engine.Shared
theorem realizesC : RealizesC :=
  gives_ofC (stopsC soundnessC kernels rows Tail.tails) splitsC isolatesC (Hop.hopsC isolatesC) (Redraw.redrawsC isolatesC)
end MoulinUnaided.Engine.Shared
