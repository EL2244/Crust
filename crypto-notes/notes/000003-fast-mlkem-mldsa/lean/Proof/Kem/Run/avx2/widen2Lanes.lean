import Proof.Kem.Run.avx2.widen2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes widen2Lanes widen2.fn ((widen 2).claim avx2)
end PQ.Kem.Run.avx2
