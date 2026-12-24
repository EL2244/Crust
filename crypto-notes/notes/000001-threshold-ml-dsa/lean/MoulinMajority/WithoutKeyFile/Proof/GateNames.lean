import MoulinMajority.WithoutKeyFile.Proof.GateJoinAll
import MoulinMajority.WithoutKeyFile.Proof.GateLife
import MoulinMajority.WithoutKeyFile.Proof.GatePass
namespace MoulinMajority.WithoutKeyFile.OnBytes
open MoulinMajority.ByteBlame.Road
theorem lowNames : LowNames := Gate.lowNames_of facts (Gate.passes_hold facts) Gate.paths_hold
end MoulinMajority.WithoutKeyFile.OnBytes
