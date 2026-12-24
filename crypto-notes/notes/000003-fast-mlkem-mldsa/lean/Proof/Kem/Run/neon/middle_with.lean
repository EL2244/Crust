import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine middle_with Code.kem_neon "fastpq_kem_middle_with_neon" (Top.Meaning.riding (jobs neon 96 [middle]) 16 24).sig
end PQ.Kem.Run.neon
