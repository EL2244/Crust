import Proof.Code.kem_avx512y
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512y
routine row_inverse2 Code.kem_avx512y "fastpq_kem_row_inverse_avx512y" (jobs avx512y 0 [rowFirst avx512y 2 true, rowFirst avx512y 2]).sig
end PQ.Kem.Run.avx512y
