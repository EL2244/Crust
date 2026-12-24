import Proof.Code.kem_avx512y
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512y
routine key_row3 Code.kem_avx512y "fastpq_kem_key_row_avx512y" (jobs avx512y 16 [keyRow avx512y 3]).sig
end PQ.Kem.Run.avx512y
