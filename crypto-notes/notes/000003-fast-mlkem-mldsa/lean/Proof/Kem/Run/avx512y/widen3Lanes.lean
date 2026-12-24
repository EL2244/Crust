import Proof.Kem.Run.avx512y.widen3
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512y
lanes widen3Lanes widen3.fn ((widen 3).claim avx512y)
end PQ.Kem.Run.avx512y
