import Proof.Left.Ran.v2.Keys
namespace PQ.Left.v2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify65 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa65_verify_v2" (dsaJob Dsa.v2 65 (some .verify))
left_run verify_mu65 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa65_verify_mu_v2" (dsaJob Dsa.v2 65 (some .verifyMu))
left_run verify_prepared65 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa65_verify_prepared_v2" (dsaJob Dsa.v2 65 (some .verifyPrepared))
left_run verify_prepared_mu65 Text.v2 (dsaTable Dsa.v2) dsaKeys "fastpq_mldsa65_verify_prepared_mu_v2" (dsaJob Dsa.v2 65 (some .verifyPreparedMu))
end PQ.Left.v2
