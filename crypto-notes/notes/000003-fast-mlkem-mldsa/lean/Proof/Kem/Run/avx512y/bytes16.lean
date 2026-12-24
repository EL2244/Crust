import Proof.Code.kem_avx512y
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512y
routine bytes16 Code.kem_avx512y "fastpq_kem_bytes16_avx512y" (jobs avx512y 0 [noiseBytes 2 4]).sig
end PQ.Kem.Run.avx512y
