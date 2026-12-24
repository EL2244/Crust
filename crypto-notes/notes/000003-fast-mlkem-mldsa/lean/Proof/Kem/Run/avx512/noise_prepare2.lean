import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine noise_prepare2 Code.kem_avx512 "fastpq_kem_noise_prepare2_avx512" (jobs avx512 8 [noisePrepare avx512 2]).sig
end PQ.Kem.Run.avx512
