import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine finish_v4 Code.kem_neon "fastpq_kem_finish_v4_neon" (jobs neon 0 [finishV 4]).sig
end PQ.Kem.Run.neon
