import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine expand10 Code.kem_neon "fastpq_kem_expand10_neon" (jobs neon 0 [expandFirst 10]).sig
end PQ.Kem.Run.neon
