import Proof.Left.Ran.avx2.Keys
namespace PQ.Left.avx2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run sign_prepared_mu65 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa65_sign_prepared_mu_avx2" (dsaJob Dsa.avx2 65 (some .signPreparedMu))
end PQ.Left.avx2
