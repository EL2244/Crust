-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.All`.
import MoulinHelped.Adaptive.Static.Proof.AlgShift
import MoulinHelped.Adaptive.Static.Proof.EarlyAll
import MoulinHelped.Adaptive.Static.Proof.Invariants.All
import MoulinHelped.Adaptive.Static.Proof.Packed.RedrawAll
import MoulinHelped.Adaptive.Static.Proof.PostAll
import MoulinHelped.Adaptive.Static.Proof.Redraw.Bridge
import MoulinHelped.Adaptive.Static.Proof.Redraw.Hand
import MoulinHelped.Adaptive.Static.Proof.Redraw.Shape
import MoulinHelped.Adaptive.Static.Proof.Redraw.Swap
import MoulinHelped.Adaptive.Static.Proof.Redraw.Top
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
theorem redraws : Redraws :=
  redraws_of (early_of keeps) (posterior keeps) shapes (swapsRun shifts padsMove) (swapsHand shifts padsMove)
    swapsPack (bridges keeps passed) (afters keeps passed)
end MoulinHelped.Adaptive
