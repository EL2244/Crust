import Proof.Kem.Run.avx512y.forward
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes forwardLanes forward.fn ((forwardRest avx512y).claim avx512y)
end PQ.Kem.Run.avx512y
