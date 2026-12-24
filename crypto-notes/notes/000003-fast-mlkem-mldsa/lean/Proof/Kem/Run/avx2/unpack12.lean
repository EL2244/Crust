import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine unpack12 Code.kem_avx2 "fastpq_kem_unpack12_avx2" (jobs avx2 0 [unpack12]).sig
end PQ.Kem.Run.avx2
