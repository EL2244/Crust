import Proof.Kem.Run.avx512.noise_prepare3
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes noise_prepare3Lanes noise_prepare3.fn ((noisePrepare avx512 3).claim avx512)
end PQ.Kem.Run.avx512
