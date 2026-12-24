import Aggregate.Inner.Proof.Verifier.Bot
import Aggregate.Inner.Proof.Verifier.Mass
import Aggregate.Unregistered.Proof.Inner.Roots
import Aggregate.Unregistered.Proof.Inner.XLink

namespace Aggregate.Iop.Inner.Any.XLink

open Aggregate.Iop.Inner.Trees

theorem xlink_sound : XLinkStmt := xlink_sound_of dense_sound (roots_sound dense_sound bot_sound)

theorem xlink_live : XLinkLiveStmt := xlink_live_of dense_live (roots_live dense_live bot_live)

end Aggregate.Iop.Inner.Any.XLink
