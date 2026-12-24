import Proof.Code.kem_avx512y
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512y
routine prepare Code.kem_avx512y "fastpq_kem_prepare_avx512y" (jobs avx512y 0 [prepare avx512y true, prepare avx512y]).sig
end PQ.Kem.Run.avx512y
