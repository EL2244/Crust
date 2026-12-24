import Proof.Kem.Run.avx512.noise_ntt2
import Proof.Kem.Claims
import Proof.Lanes.Command
namespace PQ.Kem.Run.avx512
lanes noise_ntt2Lanes noise_ntt2.fn ((noiseNtt avx512 2).claim avx512)
end PQ.Kem.Run.avx512
