import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine row2_with Code.kem_neon "fastpq_kem_row2_with_neon" (Top.Meaning.riding (jobs neon 96 [rowFirst neon 2]) 0 16).sig
end PQ.Kem.Run.neon
