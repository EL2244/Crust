import Proof.Kem.Run.neon.to_order
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.neon
lanes to_orderLanes to_order.fn ((toOrder neon).claim neon)
end PQ.Kem.Run.neon
