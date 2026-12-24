import Proof.Kem.Run.neon.prepare
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.neon
lanes prepareLanes prepare.fn ((prepare neon).claim neon)
end PQ.Kem.Run.neon
