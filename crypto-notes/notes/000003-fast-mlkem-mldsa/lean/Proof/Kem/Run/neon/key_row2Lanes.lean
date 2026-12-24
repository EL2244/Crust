import Proof.Kem.Run.neon.key_row2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.neon
lanes key_row2Lanes key_row2.fn ((keyRow neon 2).claim neon)
end PQ.Kem.Run.neon
