import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine finish_m4 Code.kem_neon "fastpq_kem_finish_m4_neon" (jobs neon 16 [finishM 4]).sig
end PQ.Kem.Run.neon
