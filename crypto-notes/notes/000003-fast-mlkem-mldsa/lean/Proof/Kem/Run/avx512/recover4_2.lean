import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine recover4_2 Code.kem_avx512 "fastpq_kem_recover4_avx512" (jobs avx512 8 [decrypt avx512 2 4 true, decrypt avx512 2 4]).sig
end PQ.Kem.Run.avx512
