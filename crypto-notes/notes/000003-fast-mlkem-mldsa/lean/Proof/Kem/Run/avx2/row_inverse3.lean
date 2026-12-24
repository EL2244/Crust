import Proof.Code.kem_avx2
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx2
routine row_inverse3 Code.kem_avx2 "fastpq_kem_row_inverse_avx2" (jobs avx2 0 [rowFirst avx2 3 true, rowFirst avx2 3]).sig
end PQ.Kem.Run.avx2
