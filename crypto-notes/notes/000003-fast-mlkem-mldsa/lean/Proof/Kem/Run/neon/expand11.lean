import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine expand11 Code.kem_neon "fastpq_kem_expand11_neon" (jobs neon 16 [expandFirst 11]).sig
end PQ.Kem.Run.neon
