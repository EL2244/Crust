import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine row3_with Code.kem_neon "fastpq_kem_row3_with_neon" (Top.Meaning.riding (jobs neon 112 [rowFirst neon 3]) 0 16).sig
end PQ.Kem.Run.neon
