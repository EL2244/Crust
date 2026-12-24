import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine compress11_4 Code.kem_avx512 "fastpq_kem_compress11_avx512" (jobs avx512 8 [encryptU avx512 4 11]).sig
end PQ.Kem.Run.avx512
