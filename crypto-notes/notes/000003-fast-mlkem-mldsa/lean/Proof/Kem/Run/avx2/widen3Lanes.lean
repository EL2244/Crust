import Proof.Kem.Run.avx2.widen3
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx2
lanes widen3Lanes widen3.fn ((widen 3).claim avx2)
end PQ.Kem.Run.avx2
