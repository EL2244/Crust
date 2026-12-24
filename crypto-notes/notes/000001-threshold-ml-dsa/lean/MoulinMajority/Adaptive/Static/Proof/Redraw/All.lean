-- Counterpart under static corruption: `MoulinMajority.Proof.Redraw.All`.
import MoulinMajority.Adaptive.Static.Proof.EarlyAll
import MoulinMajority.Adaptive.Static.Proof.Invariants.All
import MoulinMajority.Adaptive.Static.Proof.Packed.RedrawAll
import MoulinMajority.Adaptive.Static.Proof.PostAll
import MoulinMajority.Adaptive.Static.Proof.Redraw.Bridge
import MoulinMajority.Adaptive.Static.Proof.Redraw.Hand
import MoulinMajority.Adaptive.Static.Proof.Redraw.Shape
import MoulinMajority.Adaptive.Static.Proof.Redraw.Swap
import MoulinMajority.Adaptive.Static.Proof.Redraw.Top
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
theorem redraws : Redraws :=
  redraws_of (early_of keeps) (posterior keeps) shapes (swapsRun shifts padsMove) (swapsHand shifts padsMove)
    swapsPack (bridges keeps passed) (afters keeps passed)
end MoulinMajority.Adaptive
