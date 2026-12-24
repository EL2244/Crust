import Proof.Code.kem_avx512y
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512y
routine select4 Code.kem_avx512y "fastpq_kem_select_avx512y" (select avx512y 1568 0).sig
end PQ.Kem.Run.avx512y
