import Proof.Code.kem_avx512y
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512y
routine compress5 Code.kem_avx512y "fastpq_kem_compress5_avx512y" (jobs avx512y 0 [compressV 5]).sig
end PQ.Kem.Run.avx512y
