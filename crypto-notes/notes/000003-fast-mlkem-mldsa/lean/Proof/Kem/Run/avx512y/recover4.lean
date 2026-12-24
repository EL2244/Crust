import Proof.Code.kem_avx512y
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512y
routine recover4 Code.kem_avx512y "fastpq_kem_recover4_avx512y" (jobs avx512y 0 [recover 4]).sig
end PQ.Kem.Run.avx512y
