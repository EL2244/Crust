import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine noise_ntt3 Code.kem_avx512 "fastpq_kem_noise_ntt3_avx512" (jobs avx512 8 [noiseNtt avx512 3]).sig
end PQ.Kem.Run.avx512
