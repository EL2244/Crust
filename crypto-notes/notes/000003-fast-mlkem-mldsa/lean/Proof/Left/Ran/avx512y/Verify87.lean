import Proof.Left.Ran.avx512y.Keys
namespace PQ.Left.avx512y
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify87 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa87_verify_avx512y" (dsaJob Dsa.avx512y 87 (some .verify))
left_run verify_mu87 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa87_verify_mu_avx512y" (dsaJob Dsa.avx512y 87 (some .verifyMu))
left_run verify_prepared87 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa87_verify_prepared_avx512y" (dsaJob Dsa.avx512y 87 (some .verifyPrepared))
left_run verify_prepared_mu87 Text.avx512y (dsaTable Dsa.avx512y) dsaKeys "fastpq_mldsa87_verify_prepared_mu_avx512y" (dsaJob Dsa.avx512y 87 (some .verifyPreparedMu))
end PQ.Left.avx512y
