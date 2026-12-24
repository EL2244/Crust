import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine compress4 Code.kem_avx2 "fastpq_kem_compress4_avx2" (jobs avx2 0 [compressV 4]).sig
end PQ.Kem.Run.avx2
