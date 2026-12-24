import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine select3 Code.kem_avx2 "fastpq_kem_select_avx2" (select avx2 1088 0).sig
end PQ.Kem.Run.avx2
