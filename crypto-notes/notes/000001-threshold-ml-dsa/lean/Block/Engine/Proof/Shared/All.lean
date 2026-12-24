import Block.Engine.Proof.KerTop
import Block.Engine.Proof.Shared.HopTop
import Block.Engine.Proof.Shared.RedrawTop
import Block.Engine.Proof.Shared.Rows
import Block.Engine.Proof.Shared.RunIso
import Block.Engine.Proof.Shared.RunSplit
import Block.Engine.Proof.Shared.RunStop
import Block.Engine.Proof.Shared.Top
import Block.Engine.Proof.Sound
open MoulinBlock.Engine
namespace MoulinBlock.Engine.Shared
theorem realizes : Realizes :=
  gives_of (stops soundness kernels rows Tail.tails) splits isolates (Hop.hops isolates) (Redraw.redraws isolates)
end MoulinBlock.Engine.Shared
