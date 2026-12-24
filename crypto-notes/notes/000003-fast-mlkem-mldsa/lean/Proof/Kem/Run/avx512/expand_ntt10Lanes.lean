import Proof.Kem.Run.avx512.expand_ntt10
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes expand_ntt10Lanes expand_ntt10.fn ((expandNtt avx512 10).claim avx512)
end PQ.Kem.Run.avx512
