import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine compress5_4 Code.kem_avx512 "fastpq_kem_compress5_avx512" (jobs avx512 8 [encryptV avx512 4 5]).sig
end PQ.Kem.Run.avx512
