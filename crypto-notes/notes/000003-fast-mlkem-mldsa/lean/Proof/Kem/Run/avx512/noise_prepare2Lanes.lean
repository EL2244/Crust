import Proof.Kem.Run.avx512.noise_prepare2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes noise_prepare2Lanes noise_prepare2.fn ((noisePrepare avx512 2).claim avx512)
end PQ.Kem.Run.avx512
