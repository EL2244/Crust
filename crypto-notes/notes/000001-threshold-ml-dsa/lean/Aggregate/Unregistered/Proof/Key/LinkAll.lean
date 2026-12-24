import Aggregate.Unregistered.Proof.Key.LinkPt
import Aggregate.Unregistered.Proof.Key.Weight

namespace Aggregate.Circuit.Unregistered

theorem link_all : LinkStmt :=
  ⟨link_sets, link_sound, fun E _ _ X cw => ⟨fun n z cs => link_weigh E X cw n z cs, closed_weight E X cw⟩, pt_forms⟩

end Aggregate.Circuit.Unregistered
