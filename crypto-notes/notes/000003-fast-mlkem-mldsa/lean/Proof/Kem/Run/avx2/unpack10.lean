import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine unpack10 Code.kem_avx2 "fastpq_kem_unpack10_avx2" (jobs avx2 0 [expandFirst 10]).sig
end PQ.Kem.Run.avx2
