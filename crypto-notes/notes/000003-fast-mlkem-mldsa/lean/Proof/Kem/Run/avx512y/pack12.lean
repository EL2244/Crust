import Proof.Code.kem_avx512y
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512y
routine pack12 Code.kem_avx512y "fastpq_kem_pack12_avx512y" (jobs avx512y 0 [pack12 avx512y]).sig
end PQ.Kem.Run.avx512y
