import MoulinMajority.Sealed.Adaptive.Proof.Inner.ApprovalsCoreAll
/-! # Replies that name no message -/
namespace MoulinMajority.Adaptive.Lineage
variable {G : Setup}
def Quiet : Move G → Prop | .reply _ r _ | .online (.next _ r _) => r.request.1 = [] | _ => True
end MoulinMajority.Adaptive.Lineage
