import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine prepare Code.kem_avx512 "fastpq_kem_prepare_avx512" (jobs avx512 0 [prepare avx512 true, prepare avx512]).sig
end PQ.Kem.Run.avx512
