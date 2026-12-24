import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine row4_with Code.kem_neon "fastpq_kem_row4_with_neon" (Top.Meaning.riding (jobs neon 128 [rowFirst neon 4]) 0 16).sig
end PQ.Kem.Run.neon
