import Refine.Yedoma.Proof.Layout.Whole
import Refine.Yedoma.Proof.Layout.Follow
import Refine.Yedoma.Proof.Layout.Replies
import Refine.Yedoma.Proof.Layout.RepliesReturn
import Refine.Yedoma.Proof.Orders
/-! # The claims on layouts -/
namespace Refine.Yedoma.Proof

theorem layoutFollows_on (a : Deal.DealBuilds) (b : Deal.OnLanes) : LayoutFollows := layoutFollows_of a b onOrders

end Refine.Yedoma.Proof
