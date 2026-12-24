import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine select2 Code.kem_avx512 "fastpq_kem_select_avx512" (select avx512 768 0).sig
end PQ.Kem.Run.avx512
