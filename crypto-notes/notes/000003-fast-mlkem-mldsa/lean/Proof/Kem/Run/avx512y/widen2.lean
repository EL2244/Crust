import Proof.Code.kem_avx512y
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512y
routine widen2 Code.kem_avx512y "fastpq_kem_widen2_avx512y" (jobs avx512y 0 [widen 2]).sig
end PQ.Kem.Run.avx512y
