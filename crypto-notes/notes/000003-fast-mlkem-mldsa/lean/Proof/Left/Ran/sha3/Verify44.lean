import Proof.Left.Ran.sha3.Keys
namespace PQ.Left.sha3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify44 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa44_verify_sha3" (dsaJob Dsa.sha3 44 (some .verify))
left_run verify_mu44 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa44_verify_mu_sha3" (dsaJob Dsa.sha3 44 (some .verifyMu))
left_run verify_prepared44 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa44_verify_prepared_sha3" (dsaJob Dsa.sha3 44 (some .verifyPrepared))
left_run verify_prepared_mu44 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa44_verify_prepared_mu_sha3" (dsaJob Dsa.sha3 44 (some .verifyPreparedMu))
end PQ.Left.sha3
