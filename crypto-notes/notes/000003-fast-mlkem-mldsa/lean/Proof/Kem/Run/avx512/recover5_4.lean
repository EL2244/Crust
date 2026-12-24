import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine recover5_4 Code.kem_avx512 "fastpq_kem_recover5_avx512" (jobs avx512 8 [decrypt avx512 4 5 true, decrypt avx512 4 5]).sig
end PQ.Kem.Run.avx512
