import Moulin.Proof.Engine.Top
import MoulinUnaided.Carries.Proof.Engine.End
import MoulinUnaided.Carries.Proof.Engine.EndRows
import MoulinUnaided.Carries.Proof.Engine.EndSum
import MoulinUnaided.Carries.Proof.Engine.Form
import MoulinUnaided.Carries.Proof.Engine.HopTop
import MoulinUnaided.Carries.Proof.Engine.RedrawTop
import MoulinUnaided.Carries.Proof.Engine.RunIso
import MoulinUnaided.Carries.Proof.Engine.RunSplit
import MoulinUnaided.Carries.Proof.Engine.RunStop
import MoulinUnaided.Carries.Proof.Engine.Sound
noncomputable section
namespace Moulin.Engine

theorem theoremEC : WholeC :=
  have hS : StopsC := stopsC soundnessC kernels rows Tail.tails
  End.wholeC End.plantsC hS End.drawsC splitsC isolatesC (Hiding.covers_ofC Hint.hints) (Hiding.forms_ofC Hint.hints Tail.tails)
    Tail.tails (Hop.hopsC isolatesC) (Redraw.redrawsC isolatesC) End.endsC
end Moulin.Engine
