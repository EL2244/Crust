import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine row4 Code.kem_neon "fastpq_kem_row4_neon" (jobs neon 64 [rowFirst neon 4]).sig
end PQ.Kem.Run.neon
