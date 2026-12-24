import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine recover5 Code.kem_avx2 "fastpq_kem_recover5_avx2" (jobs avx2 0 [recover 5]).sig
end PQ.Kem.Run.avx2
