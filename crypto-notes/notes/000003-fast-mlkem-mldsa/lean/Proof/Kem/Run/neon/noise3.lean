import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine noise3 Code.kem_neon "fastpq_kem_noise3_neon" (jobs neon 0 [noise3]).sig
end PQ.Kem.Run.neon
