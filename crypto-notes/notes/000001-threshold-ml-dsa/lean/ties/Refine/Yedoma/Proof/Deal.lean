import Refine.Yedoma.Proof.Deal.Build
import Refine.Yedoma.Proof.Deal.Built
import Refine.Yedoma.Proof.Deal.PlayAbsorb
import Refine.Yedoma.Proof.Deal.Played
/-! # The claims on dealings -/
namespace Refine.Yedoma
open Deal
theorem Proof.onLanes : OnLanes := fun w => ⟨fun l => ⟨count_spec l, lane_spec l, reorder_spec w l⟩, weighed_spec, planes_spec,
  add_plane_spec, new_spec, fun _ _ h => ⟨blank_spec h, knows_spec h⟩⟩
end Refine.Yedoma
