import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine expand_ntt10 Code.kem_avx512 "fastpq_kem_expand_ntt10_avx512" (jobs avx512 8 [expandNtt avx512 10]).sig
end PQ.Kem.Run.avx512
