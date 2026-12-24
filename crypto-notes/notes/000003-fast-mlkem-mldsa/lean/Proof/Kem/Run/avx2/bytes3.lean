import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine bytes3 Code.kem_avx2 "fastpq_kem_bytes3_avx2" (jobs avx2 0 [noiseBytes 3 3]).sig
end PQ.Kem.Run.avx2
