import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine pack12 Code.kem_neon "fastpq_kem_pack12_neon" (jobs neon 0 [pack12 neon]).sig
end PQ.Kem.Run.neon
