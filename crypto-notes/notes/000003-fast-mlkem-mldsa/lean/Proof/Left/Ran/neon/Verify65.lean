import Proof.Left.Ran.neon.Keys
namespace PQ.Left.neon
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify65 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa65_verify_neon" (dsaJob Dsa.neonB 65 (some .verify))
left_run verify_mu65 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa65_verify_mu_neon" (dsaJob Dsa.neonB 65 (some .verifyMu))
left_run verify_prepared65 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa65_verify_prepared_neon" (dsaJob Dsa.neonB 65 (some .verifyPrepared))
left_run verify_prepared_mu65 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa65_verify_prepared_mu_neon" (dsaJob Dsa.neonB 65 (some .verifyPreparedMu))
end PQ.Left.neon
