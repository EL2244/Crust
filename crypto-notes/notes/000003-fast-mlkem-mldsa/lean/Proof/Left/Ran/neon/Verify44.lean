import Proof.Left.Ran.neon.Keys
namespace PQ.Left.neon
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify44 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa44_verify_neon" (dsaJob Dsa.neonB 44 (some .verify))
left_run verify_mu44 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa44_verify_mu_neon" (dsaJob Dsa.neonB 44 (some .verifyMu))
left_run verify_prepared44 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa44_verify_prepared_neon" (dsaJob Dsa.neonB 44 (some .verifyPrepared))
left_run verify_prepared_mu44 Text.neon (dsaTable Dsa.neonB) dsaKeys "fastpq_mldsa44_verify_prepared_mu_neon" (dsaJob Dsa.neonB 44 (some .verifyPreparedMu))
end PQ.Left.neon
