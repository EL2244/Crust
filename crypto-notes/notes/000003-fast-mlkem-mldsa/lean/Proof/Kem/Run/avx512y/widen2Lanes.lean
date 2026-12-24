import Proof.Kem.Run.avx512y.widen2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes widen2Lanes widen2.fn ((widen 2).claim avx512y)
end PQ.Kem.Run.avx512y
