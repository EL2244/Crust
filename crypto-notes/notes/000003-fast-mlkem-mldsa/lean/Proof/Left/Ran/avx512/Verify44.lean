import Proof.Left.Ran.avx512.Keys
namespace PQ.Left.avx512
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify44 Text.avx512 (dsaTable Dsa.avx512) dsaKeys "fastpq_mldsa44_verify_avx512" (dsaJob Dsa.avx512 44 (some .verify))
left_run verify_mu44 Text.avx512 (dsaTable Dsa.avx512) dsaKeys "fastpq_mldsa44_verify_mu_avx512" (dsaJob Dsa.avx512 44 (some .verifyMu))
left_run verify_prepared44 Text.avx512 (dsaTable Dsa.avx512) dsaKeys "fastpq_mldsa44_verify_prepared_avx512" (dsaJob Dsa.avx512 44 (some .verifyPrepared))
left_run verify_prepared_mu44 Text.avx512 (dsaTable Dsa.avx512) dsaKeys "fastpq_mldsa44_verify_prepared_mu_avx512" (dsaJob Dsa.avx512 44 (some .verifyPreparedMu))
end PQ.Left.avx512
