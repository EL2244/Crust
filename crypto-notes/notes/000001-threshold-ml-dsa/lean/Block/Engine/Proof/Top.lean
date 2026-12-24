import Block.Engine.Proof.End
import Block.Engine.Proof.EndRows
import Block.Engine.Proof.EndSum
import Block.Engine.Proof.Form
import Block.Engine.Proof.HintTop
import Block.Engine.Proof.HopTop
import Block.Engine.Proof.KerRows
import Block.Engine.Proof.KerTop
import Block.Engine.Proof.RedrawTop
import Block.Engine.Proof.RunIso
import Block.Engine.Proof.RunSplit
import Block.Engine.Proof.RunStop
import Block.Engine.Proof.Sound
import Block.Engine.Proof.Tail
noncomputable section
namespace MoulinBlock.Engine

theorem theoremE : Whole :=
  have hS : Stops := stops soundness kernels rows Tail.tails
  End.whole End.plants hS End.draws splits isolates (Hiding.covers_of Hint.hints) (Hiding.forms_of Hint.hints Tail.tails)
    Tail.tails (Hop.hops isolates) (Redraw.redraws isolates) End.ends
end MoulinBlock.Engine
