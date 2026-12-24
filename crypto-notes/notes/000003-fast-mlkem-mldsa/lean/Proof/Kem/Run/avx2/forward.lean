import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine forward Code.kem_avx2 "fastpq_kem_forward_avx2" (jobs avx2 0 [forwardRest avx2]).sig
end PQ.Kem.Run.avx2
