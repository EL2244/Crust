import Common.Hops.Proof.ToolsHold
import MoulinMajority.Proof.AllKeys.ClashPickH
import MoulinMajority.Proof.AllKeys.ClashPickRho
import MoulinMajority.Proof.AllKeys.ClashSplitMain
import MoulinMajority.Proof.AllKeys.GuardEnd
open Common.Hop
namespace MoulinMajority.AllKeys
theorem clash : Clash := clash_of tools clash_end pairRare
theorem guards : Guards := guards_of tools guard_end guardRare
end MoulinMajority.AllKeys
