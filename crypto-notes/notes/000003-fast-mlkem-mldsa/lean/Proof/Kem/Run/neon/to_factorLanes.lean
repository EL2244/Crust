import Proof.Kem.Run.neon.to_factor
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.neon
lanes to_factorLanes to_factor.fn ((toFactor neon).claim neon)
end PQ.Kem.Run.neon
