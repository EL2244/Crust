import Moulin.Proof.Engine.End
import Moulin.Proof.Engine.EndRows
import Moulin.Proof.Engine.EndSum
import Moulin.Proof.Engine.Form
import Moulin.Proof.Engine.HintTop
import Moulin.Proof.Engine.HopTop
import Moulin.Proof.Engine.KerRows
import Moulin.Proof.Engine.KerTop
import Moulin.Proof.Engine.RedrawTop
import Moulin.Proof.Engine.RunIso
import Moulin.Proof.Engine.RunSplit
import Moulin.Proof.Engine.RunStop
import Moulin.Proof.Engine.Sound
import Moulin.Proof.Engine.Tail
noncomputable section
namespace Moulin.Engine

theorem theoremE : Whole :=
  have hS : Stops := stops soundness kernels rows Tail.tails
  End.whole End.plants hS End.draws splits isolates (Hiding.covers_of Hint.hints) (Hiding.forms_of Hint.hints Tail.tails)
    Tail.tails (Hop.hops isolates) (Redraw.redraws isolates) End.ends
end Moulin.Engine
