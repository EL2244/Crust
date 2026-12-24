import Proof.Left.Ran.avx512.Keys
namespace PQ.Left.avx512
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run sign_prepared44 Text.avx512 (dsaTable Dsa.avx512) dsaKeys "fastpq_mldsa44_sign_prepared_avx512" (dsaJob Dsa.avx512 44 (some .signPrepared))
end PQ.Left.avx512
