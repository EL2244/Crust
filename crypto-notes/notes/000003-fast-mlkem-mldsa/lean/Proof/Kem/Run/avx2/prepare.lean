import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine prepare Code.kem_avx2 "fastpq_kem_prepare_avx2" (jobs avx2 0 [prepare avx2 true, prepare avx2]).sig
end PQ.Kem.Run.avx2
