import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine finish_m5 Code.kem_neon "fastpq_kem_finish_m5_neon" (jobs neon 16 [finishM 5]).sig
end PQ.Kem.Run.neon
