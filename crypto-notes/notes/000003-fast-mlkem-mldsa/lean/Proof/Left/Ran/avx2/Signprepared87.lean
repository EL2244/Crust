import Proof.Left.Ran.avx2.Keys
namespace PQ.Left.avx2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run sign_prepared87 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa87_sign_prepared_avx2" (dsaJob Dsa.avx2 87 (some .signPrepared))
end PQ.Left.avx2
