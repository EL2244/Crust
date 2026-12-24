import Proof.Left.Ran.avx512y.Keys
namespace PQ.Left.avx512y
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run sign_prepared_mu65 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa65_sign_prepared_mu_avx512y" (dsaJob Dsa.avx512y 65 (some .signPreparedMu))
end PQ.Left.avx512y
