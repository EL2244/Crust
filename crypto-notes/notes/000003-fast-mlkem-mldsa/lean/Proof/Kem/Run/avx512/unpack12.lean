import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine unpack12 Code.kem_avx512 "fastpq_kem_unpack12_avx512" (jobs avx512 0 [unpack12]).sig
end PQ.Kem.Run.avx512
