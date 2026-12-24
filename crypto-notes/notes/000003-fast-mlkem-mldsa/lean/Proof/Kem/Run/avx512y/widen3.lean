import Proof.Code.kem_avx512y
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512y
routine widen3 Code.kem_avx512y "fastpq_kem_widen3_avx512y" (jobs avx512y 0 [widen 3]).sig
end PQ.Kem.Run.avx512y
