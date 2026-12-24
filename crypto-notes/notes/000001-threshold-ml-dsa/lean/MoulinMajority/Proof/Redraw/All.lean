import MoulinMajority.Proof.EarlyAll
import MoulinMajority.Proof.Invariants.All
import MoulinMajority.Proof.Packed.RedrawAll
import MoulinMajority.Proof.PostAll
import MoulinMajority.Proof.Redraw.Bridge
import MoulinMajority.Proof.Redraw.Hand
import MoulinMajority.Proof.Redraw.Shape
import MoulinMajority.Proof.Redraw.Swap
import MoulinMajority.Proof.Redraw.Top
namespace MoulinMajority
theorem redraws : Redraws :=
  redraws_of (early_of keeps) (posterior keeps) shapes (swapsRun shifts padsMove) (swapsHand shifts padsMove)
    swapsPack (bridges keeps passed) (afters keeps passed)
end MoulinMajority
