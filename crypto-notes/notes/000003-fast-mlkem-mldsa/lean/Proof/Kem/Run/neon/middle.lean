import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine middle Code.kem_neon "fastpq_kem_middle_neon" (jobs neon 48 [middle]).sig
end PQ.Kem.Run.neon
