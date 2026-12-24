import Proof.Left.Ran.v2.Keys
namespace PQ.Left.v2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify87 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa87_verify_v2" (dsaJob Dsa.v2 87 (some .verify))
left_run verify_mu87 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa87_verify_mu_v2" (dsaJob Dsa.v2 87 (some .verifyMu))
left_run verify_prepared87 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa87_verify_prepared_v2" (dsaJob Dsa.v2 87 (some .verifyPrepared))
left_run verify_prepared_mu87 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa87_verify_prepared_mu_v2" (dsaJob Dsa.v2 87 (some .verifyPreparedMu))
end PQ.Left.v2
