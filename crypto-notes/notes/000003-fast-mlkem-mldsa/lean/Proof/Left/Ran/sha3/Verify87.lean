import Proof.Left.Ran.sha3.Keys
namespace PQ.Left.sha3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify87 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa87_verify_sha3" (dsaJob Dsa.sha3 87 (some .verify))
left_run verify_mu87 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa87_verify_mu_sha3" (dsaJob Dsa.sha3 87 (some .verifyMu))
left_run verify_prepared87 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa87_verify_prepared_sha3" (dsaJob Dsa.sha3 87 (some .verifyPrepared))
left_run verify_prepared_mu87 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa87_verify_prepared_mu_sha3" (dsaJob Dsa.sha3 87 (some .verifyPreparedMu))
end PQ.Left.sha3
