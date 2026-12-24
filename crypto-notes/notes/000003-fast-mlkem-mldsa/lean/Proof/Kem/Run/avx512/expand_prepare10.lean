import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine expand_prepare10 Code.kem_avx512 "fastpq_kem_expand_prepare10_avx512" (jobs avx512 8 [expandPrepare avx512 10]).sig
end PQ.Kem.Run.avx512
