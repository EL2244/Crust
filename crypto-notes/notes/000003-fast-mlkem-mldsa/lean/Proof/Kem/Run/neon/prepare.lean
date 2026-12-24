import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine prepare Code.kem_neon "fastpq_kem_prepare_neon" (jobs neon 0 [prepare neon]).sig
end PQ.Kem.Run.neon
