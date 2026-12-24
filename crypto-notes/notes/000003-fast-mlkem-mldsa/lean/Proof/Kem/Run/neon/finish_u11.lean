import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine finish_u11 Code.kem_neon "fastpq_kem_finish_u11_neon" (jobs neon 64 [finishU 11]).sig
end PQ.Kem.Run.neon
