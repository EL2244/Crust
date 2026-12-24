import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine noise2 Code.kem_neon "fastpq_kem_noise2_neon" (jobs neon 32 [noise2]).sig
end PQ.Kem.Run.neon
