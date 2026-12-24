import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine select2 Code.kem_neon "fastpq_kem_select2_neon" (select neon 768 0).sig
end PQ.Kem.Run.neon
