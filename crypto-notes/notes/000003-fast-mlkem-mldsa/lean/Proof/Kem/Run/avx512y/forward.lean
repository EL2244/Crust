import Proof.Code.kem_avx512y
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512y
routine forward Code.kem_avx512y "fastpq_kem_forward_avx512y" (jobs avx512y 0 [forwardRest avx512y]).sig
end PQ.Kem.Run.avx512y
