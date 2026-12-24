import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine key_row2 Code.kem_neon "fastpq_kem_key_row2_neon" (jobs neon 64 [keyRow neon 2]).sig
end PQ.Kem.Run.neon
