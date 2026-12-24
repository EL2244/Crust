import MoulinHelped.Proof.GateFindAll
import MoulinHelped.Proof.GateJoinAll
import MoulinHelped.Proof.GatePass
namespace MoulinHelped.OnBytes
open MoulinHelped.ByteBlame.Road
theorem lowFinds : LowFinds := Gate.lowFinds_of facts (Gate.passes_hold facts) Gate.Empty.empty_holds
end MoulinHelped.OnBytes
