import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine pack12 Code.kem_avx2 "fastpq_kem_pack12_avx2" (jobs avx2 0 [pack12 avx2]).sig
end PQ.Kem.Run.avx2
