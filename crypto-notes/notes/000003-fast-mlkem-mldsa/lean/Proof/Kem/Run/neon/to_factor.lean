import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine to_factor Code.kem_neon "fastpq_kem_to_factor_neon" (jobs neon 64 [toFactor neon]).sig
end PQ.Kem.Run.neon
