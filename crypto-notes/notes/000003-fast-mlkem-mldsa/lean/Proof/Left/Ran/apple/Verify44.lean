import Proof.Left.Ran.apple.Keys
namespace PQ.Left.apple
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
left_run verify44 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa44_verify_apple" (dsaJob Dsa.apple 44 (some .verify))
left_run verify_mu44 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa44_verify_mu_apple" (dsaJob Dsa.apple 44 (some .verifyMu))
left_run verify_prepared44 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa44_verify_prepared_apple" (dsaJob Dsa.apple 44 (some .verifyPrepared))
left_run verify_prepared_mu44 Text.apple (dsaTable Dsa.apple) dsaKeys "fastpq_mldsa44_verify_prepared_mu_apple" (dsaJob Dsa.apple 44 (some .verifyPreparedMu))
end PQ.Left.apple
