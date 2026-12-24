import MoulinHelped.Proof.GateJoinAll
import MoulinHelped.Proof.GateLife
import MoulinHelped.Proof.GatePass
namespace MoulinHelped.OnBytes
open MoulinHelped.ByteBlame.Road
theorem lowNames : LowNames := Gate.lowNames_of facts (Gate.passes_hold facts) Gate.paths_hold
end MoulinHelped.OnBytes
