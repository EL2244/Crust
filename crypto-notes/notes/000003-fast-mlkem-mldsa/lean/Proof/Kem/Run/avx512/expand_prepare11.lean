import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine expand_prepare11 Code.kem_avx512 "fastpq_kem_expand_prepare11_avx512" (jobs avx512 8 [expandPrepare avx512 11]).sig
end PQ.Kem.Run.avx512
