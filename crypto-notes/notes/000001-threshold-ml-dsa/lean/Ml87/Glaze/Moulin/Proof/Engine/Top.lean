import Ml87.Glaze.Moulin.Proof.Engine.End
import Ml87.Glaze.Moulin.Proof.Engine.EndRows
import Ml87.Glaze.Moulin.Proof.Engine.EndSum
import Ml87.Glaze.Moulin.Proof.Engine.Form
import Ml87.Glaze.Moulin.Proof.Engine.HintTop
import Ml87.Glaze.Moulin.Proof.Engine.HopTop
import Ml87.Glaze.Moulin.Proof.Engine.KerRows
import Ml87.Glaze.Moulin.Proof.Engine.KerTop
import Ml87.Glaze.Moulin.Proof.Engine.RedrawTop
import Ml87.Glaze.Moulin.Proof.Engine.RunIso
import Ml87.Glaze.Moulin.Proof.Engine.RunSplit
import Ml87.Glaze.Moulin.Proof.Engine.RunStop
import Ml87.Glaze.Moulin.Proof.Engine.Sound
import Ml87.Glaze.Moulin.Proof.Engine.Tail
-- A copy of `Moulin.Proof.Engine.Top`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine

theorem theoremE : Whole :=
  have hS : Stops := stops soundness kernels rows Tail.tails
  End.whole End.plants hS End.draws splits isolates (Hiding.covers_of Hint.hints) (Hiding.forms_of Hint.hints Tail.tails)
    Tail.tails (Hop.hops isolates) (Redraw.redraws isolates) End.ends
end Moulin.Engine
