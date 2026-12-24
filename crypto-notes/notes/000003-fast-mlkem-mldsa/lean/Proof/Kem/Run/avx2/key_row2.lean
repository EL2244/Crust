import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine key_row2 Code.kem_avx2 "fastpq_kem_key_row_avx2" (jobs avx2 16 [keyRow avx2 2]).sig
end PQ.Kem.Run.avx2
