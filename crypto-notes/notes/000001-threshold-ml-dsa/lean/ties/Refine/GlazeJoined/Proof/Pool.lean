import Refine.GlazeJoined.Proof.Program
import Refine.GlazeJoined.Proof.Pool.Session
import Refine.GlazeJoined.Proof.Pool.Engine
/-! # The calls of a pool -/
namespace Refine.GlazeJoined.Pooled

theorem requests [glaze_joined.Ext] : Requests := requests'
theorem pools [glaze_joined.Ext] : Pools := Sn.pools'
theorem cancels : Cancels := cancels'
theorem seats : Seats := seats'
theorem boxed [glaze_joined.Ext] : Boxed := boxed'
theorem expands [glaze_joined.Ext] : Expands := expands'

end Refine.GlazeJoined.Pooled
