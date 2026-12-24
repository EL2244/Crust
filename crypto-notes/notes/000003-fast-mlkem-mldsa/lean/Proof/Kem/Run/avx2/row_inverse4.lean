import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine row_inverse4 Code.kem_avx2 "fastpq_kem_row_inverse_avx2" (jobs avx2 0 [rowFirst avx2 4 true, rowFirst avx2 4]).sig
end PQ.Kem.Run.avx2
