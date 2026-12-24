import Proof.Left.Ran.avx2.Keys
namespace PQ.Left.avx2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify87 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa87_verify_avx2" (dsaJob Dsa.avx2 87 (some .verify))
left_run verify_mu87 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa87_verify_mu_avx2" (dsaJob Dsa.avx2 87 (some .verifyMu))
left_run verify_prepared87 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa87_verify_prepared_avx2" (dsaJob Dsa.avx2 87 (some .verifyPrepared))
left_run verify_prepared_mu87 Text.avx2 (dsaTable Dsa.avx2) dsaKeys "fastpq_mldsa87_verify_prepared_mu_avx2" (dsaJob Dsa.avx2 87 (some .verifyPreparedMu))
end PQ.Left.avx2
