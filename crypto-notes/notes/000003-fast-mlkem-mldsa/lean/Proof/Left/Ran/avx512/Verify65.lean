import Proof.Left.Ran.avx512.Keys
namespace PQ.Left.avx512
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify65 Text.avx512 (dsaTable Dsa.avx512) dsaKeys "fastpq_mldsa65_verify_avx512" (dsaJob Dsa.avx512 65 (some .verify))
left_run verify_mu65 Text.avx512 (dsaTable Dsa.avx512) dsaKeys "fastpq_mldsa65_verify_mu_avx512" (dsaJob Dsa.avx512 65 (some .verifyMu))
left_run verify_prepared65 Text.avx512 (dsaTable Dsa.avx512) dsaKeys "fastpq_mldsa65_verify_prepared_avx512" (dsaJob Dsa.avx512 65 (some .verifyPrepared))
left_run verify_prepared_mu65 Text.avx512 (dsaTable Dsa.avx512) dsaKeys "fastpq_mldsa65_verify_prepared_mu_avx512" (dsaJob Dsa.avx512 65 (some .verifyPreparedMu))
end PQ.Left.avx512
