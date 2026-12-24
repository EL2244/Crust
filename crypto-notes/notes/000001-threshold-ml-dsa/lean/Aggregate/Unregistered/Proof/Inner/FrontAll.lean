import Aggregate.Unregistered.Proof.Inner.FrontA
import Aggregate.Unregistered.Proof.Inner.FrontBLive
import Aggregate.Unregistered.Proof.Inner.FrontLink

namespace Aggregate.Iop.Inner.Any

theorem front_live : FrontLiveStmt := fun _ _ _ _ β p l lr0 m1 g δ a hok h6 h1 hg hs h0 hδ =>
  ⟨Fr.front_a_live β hok hs h0 hδ, Fr.front_b_live β p l lr0 m1 g δ a hok h6 h1 hg hs h0 hδ⟩

theorem front_all : FrontAStmt ∧ FrontBStmt ∧ LinksStmt ∧ LinkWeightStmt ∧ FrontLiveStmt :=
  ⟨Fr.front_a, Fr.front_b, Fr.links, Fr.link_weights, front_live⟩

end Aggregate.Iop.Inner.Any
