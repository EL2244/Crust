import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine bytes16 Code.kem_avx2 "fastpq_kem_bytes16_avx2" (jobs avx2 0 [noiseBytes 2 4]).sig
end PQ.Kem.Run.avx2
