import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine to_order Code.kem_neon "fastpq_kem_to_order_neon" (jobs neon 64 [toOrder neon]).sig
end PQ.Kem.Run.neon
