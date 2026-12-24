import Proof.Kem.Run.avx2.forward
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes forwardLanes forward.fn ((forwardRest avx2).claim avx2)
end PQ.Kem.Run.avx2
