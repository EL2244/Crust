import Proof.Code.kem_neon
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.neon
routine unpack12 Code.kem_neon "fastpq_kem_unpack12_neon" (jobs neon 0 [unpack12]).sig
end PQ.Kem.Run.neon
