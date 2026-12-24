import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine unpack11 Code.kem_avx2 "fastpq_kem_unpack11_avx2" (jobs avx2 0 [expandFirst 11]).sig
end PQ.Kem.Run.avx2
