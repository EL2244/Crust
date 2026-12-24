import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine compress10_2 Code.kem_avx512 "fastpq_kem_compress10_avx512" (jobs avx512 8 [encryptU avx512 2 10]).sig
end PQ.Kem.Run.avx512
