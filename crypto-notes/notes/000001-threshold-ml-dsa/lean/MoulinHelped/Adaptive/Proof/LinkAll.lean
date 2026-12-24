import MoulinHelped.Adaptive.Proof.LinkAfter
import MoulinHelped.Adaptive.Proof.LinkAhead
import MoulinHelped.Adaptive.Proof.LinkBatch
import MoulinHelped.Adaptive.Proof.LinkBrief
import MoulinHelped.Adaptive.Proof.LinkGhost
import MoulinHelped.Adaptive.Proof.LinkGrow
import MoulinHelped.Adaptive.Proof.LinkHand
import MoulinHelped.Adaptive.Proof.LinkLift
import MoulinHelped.Adaptive.Proof.LinkMake
import MoulinHelped.Adaptive.Proof.LinkMatch
import MoulinHelped.Adaptive.Proof.LinkMoveEnter
import MoulinHelped.Adaptive.Proof.LinkTop
/-! # The game with a buffer and shadows passes to the simulator with notes -/
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Link in
theorem linksHeld : LinksHeld := linksHeld_of (afters (answers aheads) shorts strips (releases aheads) stays (shadows aheads))
  Link.firstMake Link.firstBatch Link.firstHand (lifts stays) fronts_fam queues sees grows matches_holds
end MoulinHelped.Adaptive
