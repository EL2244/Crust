import Proof.Left.Ran.avx512y.Keys
namespace PQ.Left.avx512y
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify44 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa44_verify_avx512y" (dsaJob Dsa.avx512y 44 (some .verify))
left_run verify_mu44 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa44_verify_mu_avx512y" (dsaJob Dsa.avx512y 44 (some .verifyMu))
left_run verify_prepared44 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa44_verify_prepared_avx512y" (dsaJob Dsa.avx512y 44 (some .verifyPrepared))
left_run verify_prepared_mu44 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa44_verify_prepared_mu_avx512y" (dsaJob Dsa.avx512y 44 (some .verifyPreparedMu))
end PQ.Left.avx512y
