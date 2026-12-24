import Proof.Code.kem_avx512y
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512y
routine unpack12 Code.kem_avx512y "fastpq_kem_unpack12_avx512y" (jobs avx512y 0 [unpack12]).sig
end PQ.Kem.Run.avx512y
