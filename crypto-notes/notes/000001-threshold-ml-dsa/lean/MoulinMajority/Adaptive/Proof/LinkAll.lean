import MoulinMajority.Adaptive.Proof.LinkAhead
import MoulinMajority.Adaptive.Proof.LinkBatch
import MoulinMajority.Adaptive.Proof.LinkGhost
import MoulinMajority.Adaptive.Proof.LinkHand
import MoulinMajority.Adaptive.Proof.LinkMake
import MoulinMajority.Adaptive.Proof.LinkMoveAnswer
import MoulinMajority.Adaptive.Proof.LinkMoveEnter
import MoulinMajority.Adaptive.Proof.LinkTop
/-! # The game with a buffer and shadows passes to the simulator with notes -/
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
theorem linksHeld : LinksHeld := Link.linksHeld_of (Link.answers Link.aheads) (Link.releases Link.aheads) Link.stays (Link.shadows Link.aheads)
  Link.firstMake Link.firstBatch Link.firstHand
end MoulinMajority.Adaptive
