import Proof.Kem.Run.avx512.expand_prepare10
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes expand_prepare10Lanes expand_prepare10.fn ((expandPrepare avx512 10).claim avx512)
end PQ.Kem.Run.avx512
