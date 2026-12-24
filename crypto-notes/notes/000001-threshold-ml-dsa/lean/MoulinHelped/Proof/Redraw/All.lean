import MoulinHelped.Proof.AlgShift
import MoulinHelped.Proof.EarlyAll
import MoulinHelped.Proof.Invariants.All
import MoulinHelped.Proof.Packed.RedrawAll
import MoulinHelped.Proof.PostAll
import MoulinHelped.Proof.Redraw.Bridge
import MoulinHelped.Proof.Redraw.Hand
import MoulinHelped.Proof.Redraw.Shape
import MoulinHelped.Proof.Redraw.Swap
import MoulinHelped.Proof.Redraw.Top
namespace MoulinHelped
theorem redraws : Redraws :=
  redraws_of (early_of keeps) (posterior keeps) shapes (swapsRun shifts padsMove) (swapsHand shifts padsMove)
    swapsPack (bridges keeps passed) (afters keeps passed)
end MoulinHelped
