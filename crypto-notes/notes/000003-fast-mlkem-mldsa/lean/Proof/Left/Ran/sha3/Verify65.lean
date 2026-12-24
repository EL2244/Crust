import Proof.Left.Ran.sha3.Keys
namespace PQ.Left.sha3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify65 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa65_verify_sha3" (dsaJob Dsa.sha3 65 (some .verify))
left_run verify_mu65 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa65_verify_mu_sha3" (dsaJob Dsa.sha3 65 (some .verifyMu))
left_run verify_prepared65 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa65_verify_prepared_sha3" (dsaJob Dsa.sha3 65 (some .verifyPrepared))
left_run verify_prepared_mu65 Text.sha3 (dsaTable Dsa.sha3) dsaKeys "fastpq_mldsa65_verify_prepared_mu_sha3" (dsaJob Dsa.sha3 65 (some .verifyPreparedMu))
end PQ.Left.sha3
