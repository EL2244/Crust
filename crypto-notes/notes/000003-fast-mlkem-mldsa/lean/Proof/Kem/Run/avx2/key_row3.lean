import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine key_row3 Code.kem_avx2 "fastpq_kem_key_row_avx2" (jobs avx2 16 [keyRow avx2 3]).sig
end PQ.Kem.Run.avx2
