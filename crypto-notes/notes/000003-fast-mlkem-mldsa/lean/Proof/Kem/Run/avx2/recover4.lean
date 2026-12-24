import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine recover4 Code.kem_avx2 "fastpq_kem_recover4_avx2" (jobs avx2 0 [recover 4]).sig
end PQ.Kem.Run.avx2
