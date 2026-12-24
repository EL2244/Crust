import Proof.Left.Ran.avx512y.Keys
namespace PQ.Left.avx512y
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run sign_prepared87 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa87_sign_prepared_avx512y" (dsaJob Dsa.avx512y 87 (some .signPrepared))
end PQ.Left.avx512y
