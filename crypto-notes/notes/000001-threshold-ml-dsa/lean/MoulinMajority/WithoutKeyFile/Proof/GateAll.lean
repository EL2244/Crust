import MoulinMajority.WithoutKeyFile.Proof.GateFindAll
import MoulinMajority.WithoutKeyFile.Proof.GateJoinAll
import MoulinMajority.WithoutKeyFile.Proof.GatePass
namespace MoulinMajority.WithoutKeyFile.OnBytes
open MoulinMajority.ByteBlame.Road
theorem lowFinds : LowFinds := Gate.lowFinds_of facts (Gate.passes_hold facts) Gate.Empty.empty_holds
end MoulinMajority.WithoutKeyFile.OnBytes
