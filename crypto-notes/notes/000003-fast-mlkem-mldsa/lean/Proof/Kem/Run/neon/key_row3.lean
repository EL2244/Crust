import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine key_row3 Code.kem_neon "fastpq_kem_key_row3_neon" (jobs neon 64 [keyRow neon 3]).sig
end PQ.Kem.Run.neon
