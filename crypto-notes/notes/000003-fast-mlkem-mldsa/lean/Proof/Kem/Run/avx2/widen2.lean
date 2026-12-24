import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine widen2 Code.kem_avx2 "fastpq_kem_widen2_avx2" (jobs avx2 0 [widen 2]).sig
end PQ.Kem.Run.avx2
