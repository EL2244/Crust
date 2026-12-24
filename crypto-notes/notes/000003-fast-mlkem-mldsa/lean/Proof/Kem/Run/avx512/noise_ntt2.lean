import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine noise_ntt2 Code.kem_avx512 "fastpq_kem_noise_ntt2_avx512" (jobs avx512 8 [noiseNtt avx512 2]).sig
end PQ.Kem.Run.avx512
