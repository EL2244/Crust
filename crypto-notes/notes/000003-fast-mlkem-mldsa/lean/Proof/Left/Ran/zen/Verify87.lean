import Proof.Left.Ran.zen.Keys
namespace PQ.Left.zen
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify87 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa87_verify_zen" (dsaJob Dsa.zen 87 (some .verify))
left_run verify_mu87 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa87_verify_mu_zen" (dsaJob Dsa.zen 87 (some .verifyMu))
left_run verify_prepared87 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa87_verify_prepared_zen" (dsaJob Dsa.zen 87 (some .verifyPrepared))
left_run verify_prepared_mu87 Text.zen (dsaTable Dsa.zen) dsaKeys "fastpq_mldsa87_verify_prepared_mu_zen" (dsaJob Dsa.zen 87 (some .verifyPreparedMu))
end PQ.Left.zen
