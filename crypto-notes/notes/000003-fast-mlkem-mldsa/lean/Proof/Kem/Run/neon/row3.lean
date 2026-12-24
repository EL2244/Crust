import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine row3 Code.kem_neon "fastpq_kem_row3_neon" (jobs neon 64 [rowFirst neon 3]).sig
end PQ.Kem.Run.neon
