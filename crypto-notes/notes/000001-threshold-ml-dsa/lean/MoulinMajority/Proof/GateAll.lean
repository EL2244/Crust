import MoulinMajority.Proof.GateFindAll
import MoulinMajority.Proof.GateJoinAll
import MoulinMajority.Proof.GatePass
namespace MoulinMajority.OnBytes
open MoulinMajority.ByteBlame.Road
theorem lowFinds : LowFinds := Gate.lowFinds_of facts (Gate.passes_hold facts) Gate.Empty.empty_holds
end MoulinMajority.OnBytes
