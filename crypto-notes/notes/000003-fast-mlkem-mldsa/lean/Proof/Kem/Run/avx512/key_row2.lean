import Proof.Code.kem_avx512
import Proof.Kem.Jobs
import Proof.Top.Words
namespace PQ.Kem.Run.avx512
routine key_row2 Code.kem_avx512 "fastpq_kem_key_row_avx512" (jobs avx512 0 [keyRow avx512 2]).sig
end PQ.Kem.Run.avx512
