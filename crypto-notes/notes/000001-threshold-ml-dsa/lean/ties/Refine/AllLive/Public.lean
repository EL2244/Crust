import Refine.AllLive.Main
import Refine.AllLive.Proof.Link.Run
import Refine.AllLive.Proof.Link.RunFacts
/-! # The tops on runs of the public calls -/
namespace AllLive.Tie
theorem same : Same := Linked.same_of wraps
theorem stays : Stays := Linked.stays_of wraps accepted hashes verifies
theorem headNames : HeadNames := Linked.headNames
theorem lateAside : Late := Linked.late_of wraps
theorem tagBinds : TagBinds := Linked.tagBinds_of wraps
theorem bites : Bites := Linked.bites_of wraps
end AllLive.Tie
