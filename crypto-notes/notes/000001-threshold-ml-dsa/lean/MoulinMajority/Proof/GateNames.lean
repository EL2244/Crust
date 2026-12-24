import MoulinMajority.Proof.GateJoinAll
import MoulinMajority.Proof.GateLife
import MoulinMajority.Proof.GatePass
namespace MoulinMajority.OnBytes
open MoulinMajority.ByteBlame.Road
theorem lowNames : LowNames := Gate.lowNames_of facts (Gate.passes_hold facts) Gate.paths_hold
end MoulinMajority.OnBytes
