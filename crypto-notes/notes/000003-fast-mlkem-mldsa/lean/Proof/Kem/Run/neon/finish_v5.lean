import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine finish_v5 Code.kem_neon "fastpq_kem_finish_v5_neon" (jobs neon 64 [finishV 5]).sig
end PQ.Kem.Run.neon
