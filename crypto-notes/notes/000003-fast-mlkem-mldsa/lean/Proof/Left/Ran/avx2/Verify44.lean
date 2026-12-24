import Proof.Left.Ran.avx2.Keys
namespace PQ.Left.avx2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify44 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa44_verify_avx2" (dsaJob Dsa.avx2 44 (some .verify))
left_run verify_mu44 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa44_verify_mu_avx2" (dsaJob Dsa.avx2 44 (some .verifyMu))
left_run verify_prepared44 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa44_verify_prepared_avx2" (dsaJob Dsa.avx2 44 (some .verifyPrepared))
left_run verify_prepared_mu44 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa44_verify_prepared_mu_avx2" (dsaJob Dsa.avx2 44 (some .verifyPreparedMu))
end PQ.Left.avx2
