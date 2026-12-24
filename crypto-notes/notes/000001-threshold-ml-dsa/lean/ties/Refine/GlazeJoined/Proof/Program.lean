import Refine.GlazeJoined.Proof.Pool.Text
import Refine.GlazeJoined.Proof.Gates.Follow
/-! # The layout and the program of a pool -/
namespace Refine.GlazeJoined.Pooled

theorem asModel : AsModel := asModel'
theorem places [glaze_joined.Ext] : Places := JoinedGates.Prog.places
theorem meet [glaze_joined.Ext] : Meet := JoinedGates.Prog.meet

end Refine.GlazeJoined.Pooled
