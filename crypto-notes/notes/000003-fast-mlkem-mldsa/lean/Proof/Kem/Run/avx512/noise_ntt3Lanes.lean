import Proof.Kem.Run.avx512.noise_ntt3
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes noise_ntt3Lanes noise_ntt3.fn ((noiseNtt avx512 3).claim avx512)
end PQ.Kem.Run.avx512
